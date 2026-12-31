# Which functions get Lean

**A Lean theorem for the function's contract: 274 functions. One step a Lean theorem, the rest proved by hand and read twice: 120 functions.** The two are never added as "proved". 394 functions have or are planned to have a theorem; unattached theorems: 27 of 27. Of the 274 in the first number, 8 still have a point not in Lean or a placeholder; what else a theorem leaves out is named on its page, under In Lean.

Written by the script `check` from `functions.json`; do not edit.

A function gets Lean only if at least one of these is true:

1. It rounds, or its result is an enclosure, a bound, or an allowance for rounding, overflow or lost small numbers.
2. It is exact arithmetic on which such a bound rests.
3. It carries an inequality or an identity that turns numbers into the bound.

A function that is not named here gets no Lean. If a proof needs something from such a function, the statement has it as an assumption in plain sight. Of a function that is partly glue only the step named here gets Lean.

| | functions |
|---|---|
| Lean for the function | 273 |
| Lean for one step | 120 |
| theorem is there | 393 |

## Unattached theorems (they belong to no source file)

`Common/CellForm` and `Common/ExteriorForm` are exact mathematics: the matrices of the cells and the tests outside show something about the energy form only because of them. `Common/Lengths` bounds the rows of the pairings, so that the radii pay for squares that the card loses near 0. They are not in the counts above. Listed in `shared.json`; there: 27 of 27.

| page | theorem | part of the page | what is proved |
|---|---|---|---|
| `Common/CellForm` | `constants` | step 1 (a) to (e), done | The constants of the pointwise estimates: 3/√2 and √(7/2) for the potential, 2 for the curl, the bounds for N_k, the top coefficient of r times a polynomial. |
| `Common/CellForm` | `splitting` | steps 1 (f), (g) and 2, done | The sums over infinitely many labels converge and equal means over the angles. The field is split into the part in the matrix, the part Y, and the rest. |
| `Common/CellForm` | `rows` | step 3, done | Each row square lies above its linear form in the multipliers; the couplings of a row with all labels. |
| `Common/CellForm` | `remainder` | step 4, done | One inequality for the potential of everything that is not in the matrix, for all labels at once. |
| `Common/CellForm` | `own_terms` | step 5, done | The own terms of a label pay for its tail and leave free squares. |
| `Common/CellForm` | `potential_tails` | step 6, done | The matrix part against the tails of the labels: amount 4. |
| `Common/CellForm` | `different_blocks` | step 7, done | Two different blocks: what each block pays for the coupling that no matrix contains. |
| `Common/CellForm` | `rows_and_blocks` | step 8, done | The rows of one block against the labels of all blocks: amounts 5 to 8. |
| `Common/CellForm` | `band_labels` | step 9, done | Labels that are not in a matrix but touch one: amount 9. |
| `Common/CellForm` | `off_labels` | step 10, done | All other labels, infinitely many: what they and the matrix part pay for their coupling. |
| `Common/CellForm` | `model_errors` | step 11, done | The true profile in place of its model on the cell, also with the long part; the frequency. |
| `Common/CellForm` | `holds` | step 12, done | The holds and their errors: amount 10. |
| `Common/CellForm` | `leaves_below_form` | steps 0 and 13, the theorem, done | The formulas of all blocks together lie below the exact form of the cell, and what follows for the leaves. |
| `Common/ExteriorForm` | `sum_of_cells` | step 1, conclusion (a), done | The whole form is the sum of the forms of the cells and one integral over the outside. |
| `Common/ExteriorForm` | `single_labels` | step 2, conclusion (b), done | The integral over the outside is at least a sum over single labels. |
| `Common/ExteriorForm` | `tested_labels` | step 3, done | The tests at points make the term of a label with n ≠ 0 or \|l\| > top at least 0. |
| `Common/ExteriorForm` | `square_inequality` | step 4, done | The inequality with the constant 2 outside a square. |
| `Common/ExteriorForm` | `zero_labels` | step 5, done | The labels with n = 0 and \|l\| ≤ top. |
| `Common/ExteriorForm` | `outside_nonneg` | the theorem, done | (a), (b) and (c) together: nothing negative is left outside the square of the cells. |
| `Common/Lengths` | `radii_pay` | section 1, done | If the other row of a call with a tiny row has a length of at most 8.7·10¹⁰⁸, the radii of a table pay for all squares that are lost near 0. |
| `Common/Lengths` | `nodes` | section 2, the cells of the grid and the nodes, done | From the tests of the data: lower bounds for q, for R and for s at every node of a cell without cut-off. |
| `Common/Lengths` | `interpolated_weights` | section 2, the errors of the interpolated weights, done | The error that the program computes for the interpolated weights is at most 7.2·10¹⁰ on every possible cell, and 0 in x. |
| `Common/Lengths` | `ball_sizes` | section 3, done | How the size of a ball (high word, low word and radius together) grows in each operation, up to the sum over all keys. |
| `Common/Lengths` | `basis_tables` | section 4, basis functions, derivatives, tables with their radii, done | The sums of the moduli of the basis functions and of their derivatives, with the radii of the tables. |
| `Common/Lengths` | `values_of_one_key` | section 4, the jets and the slots, done | The size of the velocity, of R·curl and of the slots 12 to 14 for one key; at most 682 scalars have one key and one name. |
| `Common/Lengths` | `rows` | section 5, the table, done | The largest entry, the length and the error length of each kind of row in the five tables. |
| `Common/Lengths` | `lengths_suffice` | section 5, the result, and section 7, done | Every length is at most 10⁹⁶, so the pairings enclose their exact numbers without a condition on the lengths. |

## adjoint/adjoint_defect.py

| function | lines | Lean | what is proved, or which step |
|---|---|---|---|
| `AdjointFormulas.slots` | 45-125 | yes, done | Exact formulas for curl, double curl, Laplacian and divergence; the residual bound rests on these identities. |
| `amplitudes` | 206-226 | yes, done | Turns a ball into middle and radius with rounding, and sets the floor of the radius. |
| `synthesis` | 236-257 | yes, done | Rounded Fourier sums with an error bound and a size bound. |
| `cell_bounds` | 338-550 | yes, done | The rounded cell integrals with all allowances; core of the adjoint bound. |
| `prepare` | 582-619 | one step, done | Lines 592-596: kappa_bound = float(bound) * UP is not below the exact bound. |
| `evaluate` | 622-654 | one step, done | Line 639 in the loop 629-639: S += S1, the rounded sum over cells. Not the recheck 640-652. |
| `dual_norm_bounds` | 662-685 | yes, done | Rounded formula that turns the integrals into the dual norm bound. |

## adjoint/adjoint_stage.py

| function | lines | Lean | what is proved, or which step |
|---|---|---|---|
| `_decimal_up` | 124-129 | yes, done | Writes an upper bound as decimal, with rounding and allowance. |
| `_midpoint_and_error` | 150-153 | yes, done | Rounds the midpoint to 30 digits and bounds the error. |
| `merge` | 156-244 | one step, done | Lines 184-188 (exact dbeta and kappa bound), 200-220 (combinations, delta_Ms), 224-236 (norms, e_row, m0, m1). Not reading and comparing the parts. |

## adjoint/field_algebra.py

| function | lines | Lean | what is proved, or which step |
|---|---|---|---|
| `advection_pair` | 10-21 | yes, done | Vector identity for the advection terms, with rounding. |
| `square_norm` | 24-26 | yes, done | Identity for the squared modulus, with rounding. |
| `gradient_square` | 38-43 | yes, done | Identity for the squared gradient in the moving frame, with rounding. |
| `gradient_transpose` | 46-52 | yes, done | Identity for the transposed gradient applied to a field, with rounding. |

## adjoint/norms.py

| function | lines | Lean | what is proved, or which step |
|---|---|---|---|
| `gradient_frame` | 33-66 | yes, done | Nine rounded components of the gradient with radii. |
| `l3_bound` | 125-179 | yes, done | Interpolation inequality L3 from L2 and L4, with rounded sums. |
| `cell_norms` | 194-257 | yes, done | Rounded cell integrals of values, gradients and their powers. |
| `prepare` | 260-292 | one step, done | Lines 269-275 (kappa bound rounded up, below 0.05) and 278-282 (R_m as exact fraction). |
| `evaluate` | 295-324 | one step, done | Lines 316-317 (rounded sum over cells) and 322 (R_m rounded down). |
| `norm_bounds` | 331-383 | yes, done | Turns the sums into norm bounds, with Sobolev type steps and rounding. |

## adjoint/norms_stage.py

| function | lines | Lean | what is proved, or which step |
|---|---|---|---|
| `_decimal_up` | 96-99 | yes, done | Writes an upper bound as decimal, with rounding and allowance. |
| `merge` | 102-137 | one step, done | Lines 124-135: exact kappa test, the row bound g3 over the box, decimals upwards. |

## adjoint/second_model.py

| function | lines | Lean | what is proved, or which step |
|---|---|---|---|
| `_cell` | 110-145 | yes, done | Rounded upper sums of squared amplitudes over the nodes. |
| `_upper_decimal` | 152-154 | yes, done | Writes an upper bound as decimal with an allowance. |
| `second_model_distance` | 157-235 | one step, done | Lines 181-207 (sums, allowance, roots) and 222-235 (Agmon, minimum, eps). Not the two sweeps and joining 168-176, 209-216. |

## arith/backends.py

| function | lines | Lean | what is proved, or which step |
|---|---|---|---|
| `BallBackend.table` | 186-213 | yes, done | Turns Arb balls into double pairs and adds a rounding allowance to the radius. |
| `BallBackend.scale` | 220-226 | yes, done | Its result is an enclosure of c X; eleven other contracts rest on such calls. |
| `BallBackend.evaluate` | 228-229 | yes, done | The stored result encloses the exact expression, a rounded sum or difference such as A - B. |
| `BallBackend.product` | 239-242 | yes, done | Its result is an enclosure of the product by the residue way. |
| `BallBackend.product_nt` | 247-287 | one step, done | Line 286: joined radius of real and imaginary part, (r1+r2)(1+2^-51), rounded to nearest. |
| `BallBackend.mm` | 292-297 | yes, done | Its result is an enclosure of X Y, for the short and the long way. |
| `BallBackend.hm` | 299-309 | yes, done | Its result is an enclosure of X* Y, for the short and the long way. |
| `BallBackend.accumulate` | 316-318 | yes, done | The rounded sum S + f X at listed places encloses the exact one. |
| `BallBackend.adjoint` | 323-324 | yes, done | Exact: conjugate and transpose of a table of balls. |
| `BallBackend.add_into` | 338-344 | yes, done | The rounded sum S + X at listed places encloses the exact one. |

## arith/balls.py

| function | lines | Lean | what is proved, or which step |
|---|---|---|---|
| `rational_to_ball` | 203-220 | yes, done | Rounds a fraction to a pair and rounds the exact error upwards. |
| `Ball.from_data` | 269-284 | one step, done | Line 280: the rounded test \|l\| <= RN(2^-53 \|h\|) and what it gives for the low word, also near 0. |
| `FusedKernel.__init__` | 514-624 | one step, done | Lines 553-556: radius nextafter(RN(r1+r2)) of a complex constant. One lemma shared with accumulate, line 1176. |
| `band_apply` | 767-790 | one step, done | Lines 781 and 786-787: the constants cm, 1+2^-51 and eta(1+2^-50), rounded allowances that band_kernel needs. |
| `ball_product` | 831-842 | yes, done | Combines integer-product error and radius norms into a rounded radius bound. |
| `ball_product_sharp` | 863-888 | yes, done | Entrywise radius from a second integer product, with rounding factors and floors. |
| `_short_constant` | 895-897 | yes, done | The rounded allowance for a sum of n products. |
| `accumulate` | 1156-1181 | one step, done | Lines 1170-1176: factor as a ball, its rounded radius, and the test that it is exactly a power of two. |
| `ball_of_pair` | 1184-1194 | yes, done | Drops tiny low words and pays with radius 2^-1000. |

## arith/fma_products.py

| function | lines | Lean | what is proved, or which step |
|---|---|---|---|
| `split_of_inner` | 47-61 | yes, done | Exact: how a product is cut into inner pieces, on which the bound of the sum rests. |

## arith/front.py

| function | lines | Lean | what is proved, or which step |
|---|---|---|---|
| `_Front.update` | 153-169 | one step, done | Lines 159-162 and 168-169: one round subtracts one exact piece of the inner sum; the returned count bounds the losses. |
| `_Front.diagonal_block` | 186-217 | one step, done | Lines 204-206 and 210-213: factor put on the grid, residual G - FF* with high word only, sums of its moduli. |
| `_Front.panel` | 219-238 | one step, done | Lines 231-236: rows put on the grid, residual B - FL* with high word only, sums of its moduli. |
| `_Front.columns` | 240-255 | one step, done | Lines 252-255: one split step; residuals of both halves and the update add up, and the rounds are counted. |
| `eliminate_front` | 258-418 | yes, done | Carries the elimination inequality and the a priori rounding term. |
| `gram_lower_bound` | 421-452 | yes, done | Diagonal shift bounds all errors, giving M' <= E + A*A. |
| `form_below_ball` | 455-480 | yes, done | Weighted radius sums become a rounded diagonal shift below the form. |

## arith/kernels/balls.cuh

| function | lines | Lean | what is proved, or which step |
|---|---|---|---|
| `pair_sum` | 14-20 | yes, done | Rounded sum of two pairs with an error bound. |
| `pair_prod` | 23-30 | yes, done | Rounded product of two pairs with an error bound. |
| `pair_fma_unnormalised` | 33-39 | yes, done | Running sum step whose accumulated error gives the short constant. |
| `mag_R` | 44-44 | yes, done | Exact: the modulus that the radius formulas use. |
| `mag_C` | 45-45 | yes, done | Modulus bound rounded upwards. |
| `mid_bound` | 48-48 | yes, done | Upper bound of the midpoint from the high word. |
| `ball_bound_R` | 51-51 | yes, done | Upper bound of \|x\| from a ball. |
| `ball_neg_R` | 56-56 | yes, done | Exact: sign of a real ball. |
| `ball_neg_C` | 57-57 | yes, done | Exact: sign of a complex ball. |
| `ball_conj_C` | 60-60 | yes, done | Exact: conjugate of a ball. |
| `ball_times_i_R` | 63-63 | yes, done | Exact: a real ball times i. |
| `ball_times_i_C` | 64-64 | yes, done | Exact: a complex ball times i. |
| `ball_re_C` | 67-67 | yes, done | Exact: real part of a ball. |
| `ball_im` | 68-68 | yes, done | Exact: imaginary part of a ball. |
| `ball_add_RR` | 86-92 | yes, done | Enclosure of a sum, with rounding. |
| `ball_add_CC` | 94-101 | yes, done | Enclosure of a complex sum, with rounding. |
| `ball_add_CR` | 104-110 | yes, done | Enclosure of complex plus real, with its own radius formula. |
| `product_radius` | 118-123 | yes, done | Radius bound of a product, rounded upwards. |
| `ball_mul_RR` | 125-133 | yes, done | Enclosure of a real product. |
| `ball_mul_CR` | 135-145 | yes, done | Enclosure of complex times real. |
| `ball_mul_CC` | 150-162 | yes, done | Enclosure of a complex product. |
| `scaled_low_part` | 168-175 | yes, done | Low word may round or be dropped near zero; the radius pays. |
| `ball_scale2_R` | 177-184 | yes, done | Scaling by a power of two with an allowance near zero. |
| `ball_scale2_C` | 186-195 | yes, done | As the real form, for each part with a common radius. |
| `ball_inv` | 201-212 | yes, done | Enclosure of 1/x by a rounded Newton step. |
| `ball_widen` | 218-222 | yes, done | Adds the product error terms to the radius, rounded upwards. |
| `band_kernel` | 281-334 | yes, done | Rounded sum of products with its radius. |
| `short_product_columns` | 394-411 | yes, done | The sum of K products and its radius bound live here. |
| `accumulate_kernel` | 445-464 | yes, done | Every form entry is summed here; the placing functions are out because this contract carries the sum. |

## arith/kernels/exact_arith.cuh

| function | lines | Lean | what is proved, or which step |
|---|---|---|---|
| `sum_exact` | 33-41 | yes, done | Sum and its exact rounding error. |
| `sum_exact_ordered` | 44-50 | yes, done | Sum and its exact error for ordered arguments. |
| `prod_exact` | 53-59 | yes, done | Product and its error, with the loss near zero. |
| `warp_sum_ru` | 63-68 | yes, done | Upper bound of a sum of 32 numbers. |
| `block_sum_ru` | 72-84 | yes, done | Upper bound of a sum in two stages. |

## arith/kernels/fma_product.cu

| function | lines | Lean | what is proved, or which step |
|---|---|---|---|
| `piece_chain` | 60-150 | yes, done | The chain rounds; most of the text moves data. |
| `sum_of_pieces` | 153-162 | yes, done | Rounded sum of the pieces with its relative error. |
| `fma_product` | 182-212 | yes, done | Sum of the losses of two rounding kernels, stated once. |

## arith/kernels/front_kernels.cuh

| function | lines | Lean | what is proved, or which step |
|---|---|---|---|
| `add_rd` | 16-16 | yes, done | Rounded operation; a definition in the model, nothing to prove. |
| `abs_sums_kernel` | 439-485 | yes, done | Weighted sums of moduli rounded upwards. |
| `sum_parts_ru_kernel` | 488-497 | yes, done | Adds partial sums upwards. |
| `fk_abs_sums` | 499-518 | yes, done | Same kind as fma_product and row_norms_by_warp; the residual bounds use the joint statement. |
| `diag_add_kernel` | 524-538 | yes, done | Diagonal change rounded downwards; the lower bound rests on it. |
| `scale_pow2_kernel` | 601-633 | yes, done | Scaling with the test for lost bits and overflow. |

## arith/kernels/residue_product.cu

| function | lines | Lean | what is proved, or which step |
|---|---|---|---|
| `nearest_int128` | 49-60 | yes, done | Rounds to an integer and bounds the rest. |
| `emit_residues` | 86-123 | yes, done | Exact residues of the integers. |
| `accumulate_digits` | 146-180 | yes, done | Exact digit sums for the reconstruction. |
| `crt_finish` | 186-218 | yes, done | Reconstructs the integer, tests its size, rounds to a pair. |
| `row_square_sum` | 224-237 | yes, done | Sum of squares rounded upwards. |
| `store_row_norm` | 241-257 | yes, done | Root rounded upwards, range test, and row exponent from the norm. |
| `row_norms_by_warp` | 260-274 | yes, done | Joint statement of three upward steps. |
| `row_norms_by_block` | 277-289 | yes, done | Same joint statement; one lemma serves both. |
| `row_rests` | 292-313 | yes, done | Upper bounds for the loss and the integer norm, with range test. |
| `row_integers` | 330-380 | yes, done | Rounds rows to integers and sums the squared rests upwards. |
| `crt_entries` | 399-439 | yes, done | The bound for the size test is rounded here. |

## arith/kernels/short_products.cuh

| function | lines | Lean | what is proved, or which step |
|---|---|---|---|
| `tile_product` | 100-310 | yes, done | Two-pass sum on a grid with its radius. |

## arith/range_monitor_numpy.py

| function | lines | Lean | what is proved, or which step |
|---|---|---|---|
| `_examine` | 79-98 | yes, done | This is the test for a lost small number. |
| `_sum_of_products` | 129-139 | yes, done | The test for lost products, itself rounded. |

## arith/range_monitor_torch.py

| function | lines | Lean | what is proved, or which step |
|---|---|---|---|
| `_DispatchMonitor.__torch_dispatch__` | 376-395 | one step, done | Lines 385-386: rounded sum of two rounded log2 values >= -1000 means that no product is lost. Under its own name; the dispatch stays out. |
| `_exact_value_nonzero` | 410-423 | yes, done | Says when a small or zero result is a loss; half of the test in _product_like. |
| `_product_like` | 426-441 | one step, done | Line 440 with the answer of _exact_value_nonzero: \|x'\| < 2^-1000 and exact value not 0. Same lemma as in _examine. |

## arith/residue_product.py

| function | lines | Lean | what is proved, or which step |
|---|---|---|---|
| `choose_moduli` | 63-82 | yes, done | The product of the moduli must exceed the range; every exact product rests on it. |
| `square_root_of_minus_one` | 121-122 | yes, done | Exact arithmetic on which the complex products by residues rest. |
| `ModuliPlan.digits` | 149-152 | yes, done | Exact digits from which the product is put together again. |
| `residue_products` | 286-318 | yes, done | Exact 32-bit sums and reduction modulo p. |
| `exact_pow2` | 321-329 | yes, done | Builds 2^e from bits; below -1074 it gives 0, which bounds must pay. |
| `to_integers` | 368-413 | one step, done | Line 410: new norm (norm+rest)(1+2^-50) after quantising; line 401: enough words for the integers. Also the joint statement on norm, rest and integers. |
| `modular_tile` | 416-440 | one step, done | Lines 434-439: residues of the pieces of the inner length add up modulo p to the residue of the whole sum. Same lemma as ResidueSum.accumulate. |
| `crt_tile` | 443-464 | yes, done | Exact arithmetic on which the bound of the long product rests: one tile from its residues. |
| `product_of_integers` | 467-496 | yes, done | Exact arithmetic on which the bound of the long product rests: all tiles together. |
| `error_bound` | 536-545 | yes, done | Rounded vectors that bound the error of the integer product. |

## assembly/final_system.py

| function | lines | Lean | what is proved, or which step |
|---|---|---|---|
| `real_form` | 58-197 | one step, done | lines 93 and 96-97: rounded, inflated loss per real row; lines 156-163: exact identity complex entry -> 2x2 real block with signs and factor. Not the reading, hashing, probe or cutting into pieces. |
| `sweep_phase` | 641-717 | one step, done | Line 694 with FinalSystem.count (589-596): the doubled complex inequality joins the real one, and the negative squares add up. |

## bounds/arb_tables.py

| function | lines | Lean | what is proved, or which step |
|---|---|---|---|
| `ball_pair` | 16-21 | yes, done | Rounds an Arb interval to three doubles; the radius pays the loss. |
| `band_table` | 30-40 | one step, done | the common additive error eta from kappa and the radii, lines 39-40 |

## bounds/bernstein.py

| function | lines | Lean | what is proved, or which step |
|---|---|---|---|
| `MidRad.__add__` | 57-61 | yes, done | Rounded sum of two enclosures; the radius pays. |
| `MidRad.__mul__` | 71-76 | yes, done | Rounded product of enclosures with radius and floor against small numbers. |
| `MidRad.upper` | 90-92 | yes, done | Rounded upper bound of \|x\|. |
| `bezier_extraction` | 141-153 | yes, done | Rounds exact blossom weights; the convex combination identity carries the hull bound. |
| `differenced_coefficients` | 156-168 | yes, done | Rounded derivative coefficients with an error bound. |
| `SplineCells.__init__` | 186-206 | one step, done | the enclosure of sqrt(1-x^2), lines 203-206 |
| `bernstein_hull` | 217-237 | yes, done | Range enclosure from rounded Bernstein coefficients, with allowance for the sums. |

## bounds/cell_polynomials.py

| function | lines | Lean | what is proved, or which step |
|---|---|---|---|
| `ChebyshevGrid.prefactor` | 104-121 | one step, done | radius test and conversion of the middle to a double, lines 117-120 |
| `node_amplitudes` | 169-193 | one step, done | low word moved into the radius, line 192 |
| `chebyshev_transform` | 196-206 | yes, done | Rounded matrix of the exact interpolation identity; entry errors enter the coefficient bound. |
| `mode_on_box` | 310-365 | one step, done | division by the prefactor, transform and coefficient error, lines 330-341; removal of coefficients beyond the degree, lines 349-363 |
| `cell_entry` | 368-387 | one step, done | the summed error err_sum, line 373 |
| `range_summary` | 425-475 | one step, done | Lines 431-433 and 458-474: rounded bounds of log2 of the prefactors on a cell. |

## bounds/second_model_summary.py

| function | lines | Lean | what is proved, or which step |
|---|---|---|---|
| `second_model_suprema` | 28-51 | yes, done | Rounded steps to the final bounds sup_S and sup_curl. |

## bounds/second_model_suprema.py

| function | lines | Lean | what is proved, or which step |
|---|---|---|---|
| `_up` | 56-57 | yes, done | The one step that raises a bound; it pays earlier roundings. |
| `ellipse_arcs` | 64-74 | yes, done | Rounded centres and radius that cover the ellipse. |
| `bernstein_radius` | 77-82 | yes, done | Rounded bound for Chebyshev polynomials off the interval. |
| `_floor_at_zero` | 85-88 | yes, done | Rounded lower bound of a distance, used as a divisor. |
| `t_bounds` | 91-137 | yes, done | Rounded bounds of the radial factors on ellipses and intervals. |
| `theta_bounds` | 140-171 | yes, done | Rounded bounds of the angular factors on ellipses and intervals. |
| `chebyshev_values` | 181-187 | yes, done | Rounded recursion with error 2u k^2. |
| `chebyshev_zeros` | 190-193 | yes, done | Rounded sample points; their distance to the zeros enters the sampling bound. |
| `extreme_eigenvalues` | 196-213 | yes, done | Rounded eigenvalue formula with an error bound. |
| `_Cell.__init__` | 225-243 | one step, done | outward rounded angles ha and hb, lines 238-241 |
| `_sub_cell_suprema` | 249-725 | one step, done | all outputs, from the majorants and the values at the nodes and samples on (tails, sampling, sums, eigenvalue, speeds). Not the majorants of step 1 nor the rounding of those values (steps 4, 6, 8, 10, 11), which are hypotheses |
| `suprema_of_rows` | 740-803 | one step, done | upward conversion to 32 bits, line 788, with the comparison in line 789 |

## cells/band_closing.py

| function | lines | Lean | what is proved, or which step |
|---|---|---|---|
| `_largest_line_sum` | 31-37 | yes, done | Rounded upper bound of the largest line sum of a ball matrix; the norm bound rests on it. |
| `closing_factor` | 40-52 | yes, done | Computes and tests eps with \|LGL*-I\| <= eps; the division by 1-eps rests on it. |
| `closing_factor_lazy` | 55-65 | one step, done | Lines 63-65: residual ball E and eps. Same lemma as closing_factor, with eps < 1 as hypothesis. |
| `BandTerms.band_terms` | 73-197 | yes, done | Eliminates a band mode: squares divided by weight times share, tail divided by 1-theta_B. |
| `BandTerms._band_port_terms` | 199-272 | yes, done | Same elimination for port columns, with coefficient alpha minus 1 and factor -1/(Lam alpha). Proved in Lean only for the return with port_band = 0, as in the certified run. |
| `Closings.close_sources` | 433-530 | yes, done | Eliminates the collected sources: 1/(1-eps), the y split with weights W, and the test on their sum. |
| `Closings.ports_times` | 532-546 | yes, done | One round of a sum of ball products. |

## cells/block_leaves.py

| function | lines | Lean | what is proved, or which step |
|---|---|---|---|
| `CellLeaves.run` | 256-442 | one step, done | lines 426-432: uncoupled leaf, T* X T by ball products, then batch_from_ball |

## cells/block_zero.py

| function | lines | Lean | what is proved, or which step |
|---|---|---|---|
| `scaled_sum` | 86-104 | yes, done | Rounded double-word addition with an error bound. |
| `add_real_form` | 154-172 | one step, done | Lines 170-172 with re_part (49-54): identity complex entry to real entries with signs. |
| `schur_loss` | 175-184 | yes, done | Rounded weighted line sums that bound the rounding error of the form. |
| `subtract_loss` | 187-194 | yes, done | Adds the losses, rounds up and lowers the diagonal by them. |
| `congruence_pair` | 202-243 | yes, done | Ball congruence T*ST, then a pair of matrices whose form lies below it. |
| `RealBlockZero.real_leaf` | 442-462 | one step, done | lines 454-461: loss (a+b)*SUM_UP of one piece, and the sum over the pieces |

## cells/budgets.py

| function | lines | Lean | what is proved, or which step |
|---|---|---|---|
| `raise_` | 18-20 | yes, done | Rounding allowance: rounds a number upwards. |
| `lower_difference` | 35-37 | yes, done | Rounded lower bound of a difference. |
| `tail_budgets` | 59-118 | yes, done | Rounded budget inequality for the part of high degree, with margins. |
| `band_weights` | 121-151 | yes, done | Rounded lower bounds for the weights of band modes. |

## cells/cell_form.py

| function | lines | Lean | what is proved, or which step |
|---|---|---|---|
| `_CellFormPart2.add_pair` | 177-197 | one step, done | Lines 195-197: the ball sum f*B_yy + f*B_yy*. |
| `_CellFormPart2.subtract_square` | 216-255 | yes, done | Subtracts f\|Yy+Cv\|^2 and splits the y-y part with shares of sum at most 1. |
| `_CellFormPart2.lg_tables` | 263-275 | one step, done | Lines 271-272: ball product with the fixed table LG_TABLE and the identity behind it. Lines 273-274 reorder. |
| `_CellFormPart2._substitution` | 353-365 | yes, done | Substitution y -> y - K0 z in balls, on one side and on both. |
| `_CellFormPart2._prepare_modes` | 367-407 | one step, done | lines 392-395: S and V after the substitution, and Omega = curl of S as a ball product |
| `_CellFormPart2._own_terms` | 409-450 | yes, done | Weighted ball sums that form energy, potentials and own rows. |
| `_CellFormPart2.xk_constant` | 457-490 | yes, done | Tail bound with factor 20, the recursion coefficient in r and the budgets beta. |
| `_CellFormPart2._curl_pairing` | 492-499 | yes, done | Ball formula for the coupling of two modes through the field. |
| `_CellFormPart3._own_and_cross_potentials` | 505-647 | one step, done | lines 548-561 and 585-593 (own form and H_y), 576-578 and 643-647 (own ports), 611-616 (ports of a neighbour) |
| `_CellFormPart3._cross_port_columns` | 649-690 | one step, done | lines 681-689: the coupling formula summed over pairs, and the port-port term with -1/2 |
| `_CellFormPart3._xk_diagonal` | 692-853 | yes, done | Tail loss over the harmonics with weights w_alpha of sum at most 19/20 and coefficients rounded up. |
| `_CellFormPart4.need` | 920-948 | one step, done | lines 939-942 and 945-948 with _cross_rows (950-965): ball product and difference for the cross product |
| `_CellFormPart4.rows_against` | 973-983 | one step, done | Lines 979-981: ball product of the low rows with X. |
| `_CellFormPart4.leak` | 985-998 | yes, done | Subtracts f X*X, the loss for the part cut off. |
| `_CellFormPart4.tail_terms` | 1000-1035 | yes, done | Tail inequality for the rows, with factors 2/(lam_s share) and 1/(lam_v share). |
| `_CellFormPart4._hold_columns` | 1037-1103 | one step, done | lines 1054-1058 and 1071-1076 (table and product), 1087 and 1093-1097 (coupling and loss with -1/gamma), 1100-1101 |
| `_CellFormPart4.row_terms` | 1115-1180 | one step, done | lines 1130-1133 (multiplier terms), 1164-1166 (ports), 1169-1180 (elimination with factor 1/(1-eps)) |
| `_CellFormPart4._row_terms_part_B` | 1182-1218 | one step, done | lines 1203-1213 (factor times rows and ports), 1217-1218 (sum of closing matrices times ports) |

## cells/cell_geometry.py

| function | lines | Lean | what is proved, or which step |
|---|---|---|---|
| `curl_of` | 123-126 | yes, done | Ball subtractions with the identity for the curl; a few lines. |
| `geometry` | 186-211 | one step, done | _new_geometry, lines 233 and 238-243: weighted and unweighted Gram matrices |
| `CellGeometry.on_r` | 263-268 | yes, done | Ball product with a rounded table encloses an exact matrix acting in r. |
| `CellGeometry.on_z` | 270-277 | yes, done | The same in z; one lemma shared with on_r. |
| `CellGeometry._construct_theta` | 288-560 | yes, done | Solves the divergence and moment identities in balls; all matrices of the cell rest on it. |
| `CellGeometry._scalar_forms` | 569-640 | yes, done | Matrix of the lower bound for the energy, from inverses and ball products. |
| `CellGeometry._energies` | 648-691 | yes, done | Encloses the energy forms and the correction for the highest degrees. |
| `CellGeometry._tests` | 699-738 | yes, done | Encloses the test functions; their divergence identity is used by the rows. |
| `CellGeometry._own_rows` | 746-798 | yes, done | Integration by parts with boundary terms, in balls. |

## cells/charges.py

| function | lines | Lean | what is proved, or which step |
|---|---|---|---|
| `upward` | 43-45 | yes, done | Rounding allowance: upper bound of a rounded expression. |
| `below` | 48-50 | yes, done | Rounded lower bound of a difference. |
| `tail_perp` | 68-74 | yes, done | Three rounded upper bounds for charges. |
| `RemainderCharges.field_constants` | 240-258 | yes, done | Adds error bounds to the field constants and rounds upwards. |
| `RemainderCharges.long_harmonic_terms` | 279-292 | yes, done | Rounded upper bounds for the charges of the long harmonics. |
| `RemainderCharges._row_numbers` | 294-309 | one step, done | line 298: eps_1 is an upper bound of eps_a/(2 pi) |
| `RemainderCharges.mode_charges` | 311-363 | yes, done | Lowers the weights by the charges and sums further charges upwards. |
| `RemainderCharges.band_charges` | 365-376 | yes, done | Three rounded upper bounds for the charges of a band mode. |
| `RemainderCharges.deactivated_charges` | 392-406 | yes, done | Rounded sums of charges, raised by two factors. |

## cells/elimination.py

| function | lines | Lean | what is proved, or which step |
|---|---|---|---|
| `_entry_bound` | 49-51 | yes, done | Rounded upper bound for the modulus of a ball entry. |
| `_line_sums_bound` | 54-57 | yes, done | Largest line sum of these bounds; the norm bounds rest on it. |
| `eliminate_y` | 125-252 | yes, done | Elimination with 1/(1-excess), row multipliers and a lowered diagonal. |
| `inverse_factor` | 255-299 | yes, done | Computes eps with \|LHL*-I\| <= eps for an approximate factor. |
| `batch_from_ball` | 311-327 | yes, done | Turns radii into a lowered diagonal and tests the rounding. |
| `FrequencyForm.__init__` | 338-422 | yes, done | Eliminates y for all frequencies at once, with 1/(1-eps). |
| `FrequencyForm.block` | 435-489 | yes, done | Elimination step with norm bound, factor 1-eps-eta and a loss for the rounding. |
| `FrequencyForm.blocks` | 491-554 | yes, done | Two eliminations in balls, with eps and 2 eps as losses. |

## cells/field_products.py

| function | lines | Lean | what is proved, or which step |
|---|---|---|---|
| `FieldMultiplier.__call__` | 48-61 | yes, done | Two ball products that enclose the integrals of field times basis functions. |

## cells/global_leaf.py

| function | lines | Lean | what is proved, or which step |
|---|---|---|---|
| `split_below` | 30-38 | yes, done | Two doubles whose exact sum lies below a fraction. |

## cells/kernels/sampled_bound.cu

| function | lines | Lean | what is proved, or which step |
|---|---|---|---|
| `hermitian_positive` | 23-43 | yes, done | Rounded test of the minors with error margins; it implies positive definite. |
| `sampled_extremes` | 66-183 | yes, done | Rounded sums of the field and the tests at each sample; mode 0 is only a proposal. |

## cells/leaf_data.py

| function | lines | Lean | what is proved, or which step |
|---|---|---|---|
| `CellBlock.yg` | 137-145 | yes, done | Rounded sums raised by UP; bounds for the coupling between blocks. |
| `CellBlock.yg_split` | 147-156 | yes, done | Rounded sum of near and far part, followed by a test in fractions. |
| `CellBlock._mode` | 348-387 | one step, done | lines 360-368: charges of the shifts beyond the last block, summed and raised by UP |

## cells/leaf_setup.py

| function | lines | Lean | what is proved, or which step |
|---|---|---|---|
| `shade_down` | 29-31 | yes, done | Rounded lower bound of an exact weight. |

## cells/skeleton_maps.py

| function | lines | Lean | what is proved, or which step |
|---|---|---|---|
| `GaugedNumbering._cell_map` | 95-164 | one step, done | Lines 135-144 (moments of a half side, flux entry), 146-150 (sum in Arb), 157-161 (ball to double pair with radius). Not the numbering. |

## cells/suprema.py

| function | lines | Lean | what is proved, or which step |
|---|---|---|---|
| `roots_of_unity` | 73-81 | yes, done | High words of the table with tested error 2^-99; the sampled error rests on it. |
| `sampled_bound` | 108-159 | yes, done | Rounding error of the samples, widening and margin; gives the upper bound. |
| `CellSuprema.__init__` | 165-210 | one step, done | lines 187-193 (trace exactly 0), 195-197 (sampling factor), 203-209 (scaled Legendre tables) |
| `CellSuprema.values_at_nodes` | 216-227 | yes, done | Two ball products enclose the field at the nodes. |
| `CellSuprema.sup` | 229-254 | yes, done | Turns the sampled bound into a bound on the whole cell, with sampling factor and allowance. |
| `CellSuprema.sup_complex` | 256-269 | yes, done | The same for one shift, with a complex field. |

## cells/suprema_stage.py

| function | lines | Lean | what is proved, or which step |
|---|---|---|---|
| `charges_table` | 59-90 | one step, done | conclusion 3 for one cell, lines 74-90; not conclusions 1 and 4 |

## checks/clauses.py

| function | lines | Lean | what is proved, or which step |
|---|---|---|---|
| `double_above` | 55-62 | yes, done | Least double above a fraction. |
| `certificate` | 183-403 | one step, done | Lines 197-243 (upper ends), 245-338 (inequalities between them), 352-382 (stated values). Not 185-195, 341-349, 384-403. |
| `weights_run` | 411-435 | one step, done | Line 427: the factor times the stored bound, rounded. |
| `table_gaps` | 438-474 | one step, done | Lines 455-472: the five gaps from minima; sign of a gap against the inequality. Not the classes and column lookup. |
| `first_radial_row` | 517-572 | one step, done | Lines 527-530 (the factor covers 1/(1-t_1)^2) and 533-534 (entries not below 2^-1000). |
| `upper_double` | 582-584 | yes, done | Upper end of a ball as double. |
| `beyond_square` | 587-596 | yes, done | Rounded corner bounds with allowance decide which cells reach outside. |

## checks/data_conditions.py

| function | lines | Lean | what is proved, or which step |
|---|---|---|---|
| `holds_piece_verdict` | 433-481 | yes, done | Rounded quotients give the size limits of the holds allowance; the rest records faults. |
| `finite_log2_bounds` | 1523-1543 | yes, done | Bounds the size of the factors, so overflow and lost small numbers are excluded. |
| `finite_tau_faults` | 1604-1628 | yes, done | Exact range of the products excludes overflow and underflow; the rest tests entries. |

## checks/side_conditions.py

| function | lines | Lean | what is proved, or which step |
|---|---|---|---|
| `m2_exact` | 349-375 | yes, done | The inequality for the tail that turns the tested numbers into the bound. |

## checks/underflow.py

| function | lines | Lean | what is proved, or which step |
|---|---|---|---|
| `_note` | 40-49 | yes, done | The one fact by which the record excludes lost small numbers; counterpart of _examine. |
| `checked_single.single` | 176-180 | yes, done | Rounds to single precision and excludes lost small numbers. |

## data/read.py

| function | lines | Lean | what is proved, or which step |
|---|---|---|---|
| `Data.orbit_parameters` | 766-781 | one step, done | Line 772 with 777-780: couplings rounded to doubles, relative error at most u. |
| `Data.certificate_cells` | 838-847 | one step, done | Line 847, entry tl: row weights rounded to doubles; defect/projected_stage.py:43 pays for it. |

## defect/defect.py

| function | lines | Lean | what is proved, or which step |
|---|---|---|---|
| `upper_decimal` | 57-62 | yes, done | Writes an upper bound as decimal with an allowance. |
| `midpoint_and_radius` | 65-68 | yes, done | Rounds the midpoint and bounds the error. |
| `_quadratic_factory` | 93-110 | yes, done | Upper bound for the quadratic terms from rounded sums. |
| `defect_bounds` | 113-175 | yes, done | Triangle and Cauchy-Schwarz bounds for the defect over the box. |
| `norms_bounds` | 178-276 | yes, done | Norm bounds and pairings with radii from the stored sums. |
| `_sweep_part` | 387-486 | one step, done | Lines 399-402: the double for kappa is not below the exact bound. |

## defect/projected.py

| function | lines | Lean | what is proved, or which step |
|---|---|---|---|
| `legendre` | 41-46 | yes, done | Rounded three-term recursion with an error bound. |
| `gauss_on_card` | 52-60 | yes, done | Rounds Gauss nodes and weights with a relative error. |
| `ring_pieces` | 76-131 | yes, done | Rounded cutting of a cell with a bound for the lost area. |
| `cell_pieces` | 134-147 | one step, done | conclusion 3 for the area, for one ring, one cell and one polar cell, with the loop over the parts and the marks as hypotheses; not conclusions 1 and 2, the step to the integral, or lines 137-147 |
| `centre_half` | 152-153 | yes, done | Two rounded operations with a relative error. |
| `log_majorant` | 174-225 | one step, done | the whole bound of lines 174-225 in exact arithmetic (discs, polynomials, phase, size); not the rounding, that is the loss of at most 0.06, nor values that are not finite |
| `piece_rules` | 228-271 | yes, done | Error bound of the Gauss rule on each piece. |
| `centre_harmonics` | 276-349 | yes, done | Rounded Fourier coefficients with radii and upper weights. |
| `rounding_per_bound` | 376-405 | yes, done | Forms the allowance for rounding of the moments. |
| `fit_residual` | 438-445 | yes, done | Bounds the distance between field and fit, rounding included. |
| `projected_defect` | 452-678 | one step, done | conclusion 1 for one cell, label and component (lines 517, 554-570, 655-659 and the additions of piece_moments); rounding and loss of the three sums (lines 600, 638-642, 675-677). Not the fit degrees 499-509, log_target 518-523, plans, grouping, row lists, the integrals |
| `piece_moments` | 685-748 | yes, done | Rounded Gauss sums for the moments, with error. |
| `gram_factors` | 799-814 | yes, done | Tested bounds for the approximate inverse factors. |
| `projected_bound` | 817-891 | yes, done | Turns moments and residuals into the bound of the projected defect. |

## defect/projected_stage.py

| function | lines | Lean | what is proved, or which step |
|---|---|---|---|
| `_cells` | 25-45 | one step, done | Line 43: the raised weight w_K = f_K(1+2^-22), rounded. |
| `_merge` | 104-121 | one step, done | Lines 117-119: x_pi and R_rows raised, tau as exact product. |

## defect/ranges.py

| function | lines | Lean | what is proved, or which step |
|---|---|---|---|
| `smallest_accumulated_radius` | 96-106 | yes, done | Not only a minimum: rounded sums give a lower bound that pays for lost small numbers. |
| `factor_sizes` | 202-230 | yes, done | Rounded bounds for the size of weights, tables and nodes, against overflow and underflow. |

## elimination/factor.py

| function | lines | Lean | what is proved, or which step |
|---|---|---|---|
| `TileElimination.residues_of` | 165-175 | yes, done | Turns doubles into exact grid integers, tests that nothing was lost, and gives the row norm bound. |
| `_Sweep.update` | 214-233 | yes, done | Subtracts the exact product once with rounding; one of the counted roundings. |
| `_Sweep.diagonal` | 235-270 | one step, done | lines 259-266: rounding to the grid, exact product, residual, row sums and squared norms. Candidates, signs and inverse (241-257) are proposals: any values. |
| `_Sweep.panel` | 272-295 | one step, done | lines 288-295: rounding to the grid, exact product, residual, row and column sums. X from the stored inverse (276-287) is a proposal. |
| `_Sweep.recurse` | 297-311 | yes, done | Induction over blocks: which products were subtracted, how many roundings, and the sum of residuals. |
| `pending_surplus` | 560-566 | yes, done | Rounded sum of the losses of all parts, inflated to an upper bound. |
| `PackedFront.diag_shift` | 723-735 | yes, done | Subtracts an amount on the diagonal with rounding downwards, including the low word. |
| `PackedFront.pivot_tiles` | 761-848 | one step, done | lines 773 and 796 (rounded shift), 814 (one subtraction of earlier chunks), 826-841 (residual sums, in a tile row with the column of the tile below the diagonal, `rl` new for every chunk; squares, number of roundings), 847 (norm test). Not passes, buffers, streams, gathering or storing. |
| `PackedFront.rows_of_x` | 893-969 | one step, done | lines 925-926 (scaling), 943 (subtraction), 947-951 (residual sums: one `rl` for all chunks, added to `r` once; not the column sums of line 948 into `r` of the pivot rows), 963-968 (new units, new pending loss, norm test). Scale choice 922-923 is a proposal. |
| `PackedFront.schur_complement` | 971-1104 | one step, done | lines 1062-1064 (losses off, one rounded subtraction) and 1093-1095 (rounding to the grid 2^-92). Not streams, copies, panels or rowmax. |
| `PackedFront.conclude` | 1130-1175 | one step, done | lines 1134-1139 (norm and size tests, rounding allowance, loss), 1148 (loss below shift), 1157 (stored loss), and the resulting elimination inequality. Not checksum, random test, freeing or report. |
| `eliminate_front_dense` | 1178-1301 | one step, done | lines 1202, 1209-1210, 1242-1246 (scaling, shift, absolute sums), 1220 and 1251-1255 (residuals), 1274-1281, 1292, 1297 (loss, test, subtraction). Not random test, row scales or samples. |
| `_dense_schur` | 1304-1327 | one step, done | lines 1312-1327: one rounded subtraction per piece of columns, and the number of pieces. |

## elimination/kernels/factor.cu

| function | lines | Lean | what is proved, or which step |
|---|---|---|---|
| `words_to_pair` | 63-68 | yes, done | Turns a 96-bit integer into a pair of doubles; exactness has to be proved. |
| `extend_add` | 71-79 | yes, done | Rounded sum of two pairs with error bound 3u^2; every assembly rests on it. |
| `pack_rows` | 111-149 | one step, done | lines 127-131: rounding h and l to integers, range test, exactness test, error at most 1. Word layout and checksums stay out. |
| `unpack_rows` | 185-239 | one step, done | lines 201-206 and 216-223, 228: range test, scaling by a power of two, rounded addition, row sum rounded up. Places and checksums stay out. |
| `packed_residues` | 245-275 | one step, done | the step from stored words to residues, with the conjugate and the padding by 0 (lines 253-275). Block and thread numbering stay out. |
| `reconstruct` | 281-310 | one step, done | the arithmetic for one entry within lines 281-310: digits from residues, then the addition with crt_finish. Limits and thread numbering stay out. |
| `add_lower` | 333-372 | one step, done | the arithmetic for one entry within lines 333-372: scaling, range and size tests, rounded addition, row maximum with factor 1+2^-20. Finding places stays out. |
| `pack_piece` | 424-468 | one step, done | the arithmetic for one entry within lines 424-468: scale, rounding to integers, range test, real diagonal. Panel places, owners and checksum stay out. |

## elimination/numeric.py

| function | lines | Lean | what is proved, or which step |
|---|---|---|---|
| `eliminate_fronts` | 103-378 | one step, done | lines 329-336: rounded loss of a front without pivots; and what one front of the loop does to inequality (E), with the sum over fronts. Not storage, retries, files or card choice. |
| `eliminate_fronts.assemble` | 197-250 | one step, done | lines 241-250: error of the sum of N parts, at most 2^-104*N*a_i, and losses taken off the diagonal. Not the exponents (199-233), a proposal, nor the checksum (247). |

## elimination/stored_forms.py

| function | lines | Lean | what is proved, or which step |
|---|---|---|---|
| `_residue_tile` | 306-339 | one step, done | lines 322-333 and 336-338: exact 32-bit sum of products, reduction modulo p, addition modulo p. |
| `ResidueSum.accumulate` | 358-372 | one step, done | Lines 366-372, option ADD: residues of all chunks add up to the residue of the whole product. Same lemma as modular_tile. |
| `_pack_form` | 447-524 | one step, done | lines 482-484 (scaling, rescaled loss), 489-490 (loss including the grid error), and the resulting form not above the matrix. Exponent choice, rowmax, panels and checksum stay out. |
| `form_from_pieces` | 709-860 | one step, done | lines 750-753 (rounded sum of losses with its factor) and 801, 804 (stored loss with grid error), with the conclusion form <= matrix - losses. Pieces, cards, panels, exponents and checksum stay out. |

## exterior/labels.py

| function | lines | Lean | what is proved, or which step |
|---|---|---|---|
| `lowered` | 27-29 | yes, done | Rounded sum with an allowance; a lower bound. |
| `pointwise_test` | 32-44 | yes, done | Rounded test that proves a quadratic form non-negative. |
| `exterior_labels` | 59-286 | one step, done | Lines 89, 95-105 (row sums), 108-124 (first test), 133-139 and 146-174 (mesh bounds), 184-205 (second test), 210-213 (all larger n), 231-278 (outside). Not 67-88, 214-228, 280-286. |

## final.py

| function | lines | Lean | what is proved, or which step |
|---|---|---|---|
| `upper_end` | 76-92 | yes, done | Upper end of a ball as double. |
| `gather` | 165-180 | one step, done | Line 178: Gram entries replaced by the short text of the nearest double; pin_charge pays for it. |
| `pin_charge` | 472-493 | yes, done | Minimum of two upper bounds; part of the final inequalities. |
| `last_inequalities` | 496-673 | yes, done | The final inequalities in ball arithmetic. |

## holds/columns.py

| function | lines | Lean | what is proved, or which step |
|---|---|---|---|
| `exact_columns` | 12-31 | one step, done | conversion to 32 bits, line 25, and its cost in err2, lines 26-27 |
| `rounding_of_columns` | 58-79 | one step, done | sum of the losses over the cells and its root, line 79 |

## holds/covers.py

| function | lines | Lean | what is proved, or which step |
|---|---|---|---|
| `boundary_value` | 26-31 | yes, done | Rounded value of a piece's side; its error enters the quadrature weights. |
| `pieces` | 70-125 | one step, done | widened ranges and curves with the cover, lines 81-82, 85-91, 95-104 and 110-117 |
| `_cover_interval` | 128-162 | yes, done | Drops an interval only by a rounded gap test; the cover rests on it. |
| `Disc.__init__` | 171-175 | yes, done | Enlarges every radius to pay the rounding of centre and radius. |
| `Disc.__add__` | 177-180 | yes, done | Rounded sum of discs, an enclosure. |
| `Disc.__sub__` | 182-185 | yes, done | Own rounded difference of centres, an enclosure. |
| `Disc.__mul__` | 187-192 | yes, done | Rounded product of discs, an enclosure. |
| `Disc.inv` | 194-198 | yes, done | Rounded reciprocal with test that 0 is outside. |
| `Disc.sqrt` | 200-207 | yes, done | Rounded root of a disc in the right half plane. |
| `Disc.cos_sin` | 209-211 | yes, done | Rounded cosine and sine of a disc. |
| `Disc.upper` | 213-215 | yes, done | Rounded upper bound of the modulus. |
| `Disc.ellipse` | 217-220 | yes, done | Rounded bound of the ellipse number, which controls polynomials. |
| `param_map` | 230-271 | yes, done | Rounded or enclosed map from parameters to points of the piece. |
| `ellipse_boundary` | 289-293 | yes, done | Rounded discs that must cover the ellipse arc. |
| `ellipse_fill` | 296-305 | yes, done | Rounded discs that must cover the filled half ellipse. |
| `segment` | 308-310 | yes, done | Discs with raised radius that must cover [-1,1]; short. |

## holds/enclosures.py

| function | lines | Lean | what is proved, or which step |
|---|---|---|---|
| `raised_moduli` | 42-49 | yes, done | Rounded moduli with a floor against lost small numbers. |
| `gauss_rule` | 61-71 | yes, done | Proves the error 2e-15 of the rounded nodes and weights by an Arb test. |
| `Mesh.__init__` | 88-98 | one step, done | rounded 1-t, half widths and radii, lines 93-98 |
| `HoldErrors.__init__` | 239-284 | one step, done | Legendre norms, Lebesgue number and mode weights, lines 274-275 and 278 |
| `HoldErrors.cell` | 286-342 | yes, done | Rounded coefficients with error and majorant. |
| `HoldErrors.form` | 344-433 | yes, done | Rounded velocity and gradient formulas, also as majorant. |
| `HoldErrors._bounds` | 435-483 | yes, done | Bounds of the factors on ellipses by discs. |
| `HoldErrors._majorants` | 485-528 | one step, done | all but the degree bound for \|D_h\| |
| `HoldErrors.weights_of_pieces` | 530-554 | yes, done | Rounded linear upper bound of the width of a piece. |
| `HoldErrors.cell_errors` | 556-643 | one step, done | spline-only bound, lines 592-594; column bound, 598-603; Chebyshev remainder and acceptance, 612-621; halving, 629-634 |
| `HoldErrors._quadrature` | 645-754 | one step, done | all but the rounding of the samples, which is a hypothesis |
| `family_part` | 757-786 | one step, done | the running sum rounding2, line 774 |

## holds/fields.py

| function | lines | Lean | what is proved, or which step |
|---|---|---|---|
| `hermite_legendre_table` | 58-76 | yes, done | Exact basis change in fractions, rounded once; the errors enter HoldErrors.cell. |
| `_legendre_values` | 87-95 | yes, done | Rounded recursion with an error bound. |

## holds/merge.py

| function | lines | Lean | what is proved, or which step |
|---|---|---|---|
| `_exact` | 37-39 | yes, done | Hidden rounding: the short decimal can lie below the bound by u\|x\|. |
| `merge_parts` | 80-157 | one step, done | cell errors, lines 93-95; Gram sum and eigenvalue bound, 98-124; norms from the sums, 133-137 |

## holds/splines.py

| function | lines | Lean | what is proved, or which step |
|---|---|---|---|
| `HoldSplines.columns` | 380-456 | one step, done | scaling and gamma, lines 412-414; products with majorant and err2, 428-444; sum of err2, 453 |

## models/cell_models.py

| function | lines | Lean | what is proved, or which step |
|---|---|---|---|
| `chebyshev_values` | 56-65 | yes, done | Rounded recursion with error 1.6u k^2. |
| `StatePolynomials.__init__` | 72-107 | one step, done | rounded 1-t, half widths and radii, lines 80, 83-86 and 92 |
| `StatePolynomials._prepare` | 124-196 | one step, done | raised moduli and errors, lines 149 and 151-156; majorant and allowance, 164-176 and 182 |
| `local_coordinates` | 199-206 | yes, done | Rounded coordinates with an error bound. |
| `amplitudes` | 209-242 | yes, done | Rounded evaluation with an error bound for each amplitude. |
| `orthonormal_legendre` | 259-267 | yes, done | Rounded basis values with an error bound. |
| `quantities` | 276-279 | one step, done | the symmetric part of the gradient, line 279 |
| `radial_phase` | 282-284 | yes, done | Rounded phase with an error bound. |
| `_frobenius_along` | 287-289 | yes, done | Rounded Euclidean norm with relative error 8u. |
| `_primitive_bounds` | 372-444 | yes, done | Bounds of the factors on ellipses by discs. |
| `majorants` | 455-516 | yes, done | Rounded majorant of the difference on ellipses. |
| `_truncation` | 546-558 | yes, done | Chebyshev tail bound with rounding. |
| `_model_values` | 566-575 | yes, done | Rounded matrix product for the model with an error bound. |
| `_model_rounding` | 578-587 | yes, done | It is the allowance for rounding in _model_values. |
| `enclose` | 590-745 | one step, done | tail with Lebesgue factor, lines 618-619; sampling factor, 664; value and error at a node, 695-716; weighted sums, 723-725; final bound, 729-731 |

## orbit/box.py

| function | lines | Lean | what is proved, or which step |
|---|---|---|---|
| `parseval_program` | 285-290 | one step, done | Line 290 with the multiplicities of parseval_sums (1084): the weighted sum of squares of amplitudes is the integral, up to the weight error E. |
| `row_square` | 293-296 | yes, done | Rounded sum of squares; all error lengths rest on it. |
| `upper_end` | 302-305 | yes, done | Rounded upper end of a ball. |
| `cell_tangent` | 319-490 | one step, done | root weights, line 398; Gram rows and their error length, lines 471-473 |
| `test_field_analysis` | 493-516 | one step, done | weighted amplitudes with error, lines 508-512; test of the matrix error, 513-515 |
| `analyse_samples` | 519-527 | yes, done | Rounded Fourier analysis with an error bound. |
| `pair_with_tests` | 530-537 | one step, done | error lengths of the rows, lines 534-535 |
| `add_pairing` | 540-557 | yes, done | Rounded scalar products with a radius for all errors. |
| `cell_quadratic` | 679-805 | one step, done | product bound and the step to the integral, lines 740 and 754-756; row errors and pairings for the second-order tests, 782-802 |
| `cell_linear` | 833-871 | one step, done | rows and their error length, lines 847-848; Parseval pairing with multiplicity and weight, 860-865 |
| `cell_centre` | 1020-1079 | one step, done | Lines 1064-1068: weighted sum of \|F\|^2 over nodes and samples, divided by n_samp, bounds the integral over the cell; pairing with the test fields, lines 1069-1079 with 493-557. |

## orbit/cell_grid.py

| function | lines | Lean | what is proved, or which step |
|---|---|---|---|
| `CellGrid.table` | 173-206 | one step, done | the common additive error eta, lines 192-193 |
| `CellGrid.weights` | 280-300 | one step, done | product of the weights, line 297, and combined error E, line 300 |

## orbit/defect_program.py

| function | lines | Lean | what is proved, or which step |
|---|---|---|---|
| `evaluate_batch` | 358-406 | one step, done | Lines 389-393 and 404: ball products with the tables in x, then in t, give the jets at the nodes; the kernel gives the slot values. |

## orbit/suprema.py

| function | lines | Lean | what is proved, or which step |
|---|---|---|---|
| `cell_suprema` | 68-125 | one step, done | node factor and sampling factors, lines 78-94; squares of upper bounds, 107-108; final bound, 117-119 and 124 |
| `cell_lp` | 168-240 | one step, done | numbers of samples for exact means, lines 203-213; sum of the upper ends, 238-239 |
| `l3_bounds` | 243-255 | one step, done | root sums and their product, lines 248-253 |

## orbit/tables.py

| function | lines | Lean | what is proved, or which step |
|---|---|---|---|
| `arb_to_ball` | 66-72 | yes, done | Rounds an Arb interval to three doubles; the radius pays the loss. |
| `radial_weights_on_cell` | 213-284 | yes, done | Quadrature inequality with majorant and a rounded error E. |
| `angular_weights_on_cell` | 287-318 | yes, done | Quadrature inequality with majorant and a rounded error E. |

## orbit/torus.py

| function | lines | Lean | what is proved, or which step |
|---|---|---|---|
| `roots_of_unity` | 28-35 | one step, done | joining cosine and sine into one complex ball with radius, lines 31 and 34-35 |
| `torus_matrix` | 51-68 | one step, done | Lines 59-60 and 66-67: phase reduced modulo N, product of two roots, multiplicity. |
| `torus_samples` | 96-116 | one step, done | Lines 111-113: the real ball product of amplitudes and torus matrix encloses the real field at the samples. |
| `add_sums` | 140-169 | one step, done | rounded sum and radius with the exact test, lines 153-169 |
| `up_double` | 172-174 | yes, done | Rounds an Arb upper end upwards. |

## plane/admissible_charge.py

| function | lines | Lean | what is proved, or which step |
|---|---|---|---|
| `admissible_charges` | 41-173 | one step, done | Lines 66-73 (cells that meet), 94-111 (raised bounds), 120-160 (rooms, allowances, charge and test). Not 162-173. |

## weights/functions.py

| function | lines | Lean | what is proved, or which step |
|---|---|---|---|
| `real_upper` | 22-26 | yes, done | Rounded upper end with allowance. |
| `real_lower` | 29-33 | yes, done | Rounded lower end with allowance. |
| `_derivative_hulls` | 119-136 | yes, done | Encloses the derivatives of a spline by Bernstein coefficients. |
| `_inverse_t` | 139-143 | yes, done | Rounded upper bound of 1/t. |
| `decaying_enclosure` | 156-165 | yes, done | Bound of value and gradient of a weight. |
| `angular_enclosure` | 168-184 | yes, done | Bound of the second derivatives of a weight. |

## weights/tail.py

| function | lines | Lean | what is proved, or which step |
|---|---|---|---|
| `TailEnclosures.area` | 47-49 | yes, done | Rounded bound; the user must pay 12u. |
| `TailEnclosures.velocity` | 51-53 | yes, done | Rounded bound; the user must pay 3u. |
| `TailEnclosures.gradient` | 55-57 | yes, done | Rounded bound with a special first ring. |
| `TailEnclosures.scaled_gradient` | 59-62 | yes, done | Rounded bound with a special first ring. |
| `tail_enclosures` | 98-235 | yes, done | Forms the bounds of the tail with the reserve for rounding. |
| `CertificateCells.coefficient_bounds` | 251-262 | yes, done | Rounded sums that bound the coefficients of the form. |
| `certificate_cells` | 265-328 | one step, done | Lines 288-298 (corners moved outwards, which cells meet) and 313-320 (extremes over the lists, raised). Not matching of keys 267-285 and 299-306. |
| `tail_tests` | 341-458 | yes, done | The rounded tests that prove the pointwise inequalities of the tail. |
