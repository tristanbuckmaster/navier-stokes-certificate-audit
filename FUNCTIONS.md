# How far each function is

**A Lean theorem for the function's contract: 274 functions. One step a Lean theorem, the rest proved by hand and read twice: 120 functions.** The two are never added as "proved". 394 functions have or are planned to have a theorem; unattached theorems: 27 of 27. Of the 274 in the first number, 8 still have a point not in Lean or a placeholder; what else a theorem leaves out is named on its page, under In Lean.

Written by the script `check`; do not edit. It lists functions that do numerics. Glue is left out, and so are the functions that `functions.json` marks as planned without Lean. Exact functions do no rounding. The rounded operations of the card are standing assumptions (`Audit/Common/Assumptions.md`) and need no proof.

- **proved here**: theorem in Lean and second reading done; what the theorem leaves out is named on the page, under In Lean. The script does not follow the functions that it calls; the mark says nothing about them.
- **one step in Lean, rest by hand**: the Lean theorem, read twice, covers one step of the function only (LEAN_SCOPE.md says which). The other conclusions stand on the proof by hand on the page, read twice. Such a function is not called proved here.
- **except for `name`**: the theorem uses a function that stands in Lean only as a placeholder, "any result that its contract allows". That function has no Lean proof yet. In the first table such a theorem is counted under "except for placeholders", also if it has points not in Lean.
- **supporting files**: the files under `Support/` that the theorem or its proof rests on, directly or through others. `ArithModel` is the definition of the rounded arithmetic. The script follows the names in the Lean text; a file too many is possible, and a lemma that a tactic finds without its name is not seen.
- **read**: exact function, page confirmed by the second reader, no Lean needed.
- **theorem, second reading missing**: nobody has yet compared the Lean definition with the program.
- **page with a proof by hand, no Lean**: the page gives an argument; no machine has checked it.
- A **hole** is an assumption that nobody supplies. A **fault** is a function that does not give what its callers need.

| state | contract | short contract | exact | rounded operation | others with a section |
|---|---|---|---|---|---|
| proved here | 247 | 0 | 18 | 1 | 0 |
| proved here except for points not in Lean | 8 | 0 | 0 | 0 | 0 |
| proved here except for placeholders | 0 | 0 | 0 | 0 | 0 |
| one step in Lean, rest by hand | 118 | 0 | 2 | 0 | 0 |
| read | 0 | 0 | 1 | 0 | 0 |
| theorem, second reading missing | 0 | 0 | 0 | 0 | 0 |
| theorem without page | 0 | 0 | 0 | 0 | 0 |
| page with a proof by hand, no Lean | 0 | 0 | 99 | 7 | 13 |
| page only | 0 | 0 | 190 | 0 | 3 |
| not done | 0 | 0 | 0 | 0 | 0 |
| all | 373 | 0 | 310 | 8 | 16 |

390 of the 394 theorems rest on files under `Support/`.

Parts of a function stand with it, and have a row only if they have a section of their own.

**Glue is not "checked".** This repository says nothing about functions without a page.

## Unattached theorems (they belong to no source file)

Arguments that every run needs and that no single function of the program carries out. They are not counted in the table above. The pages stand in `Audit/Common/`. Proved here: 27 of 27.

| page | theorem | part of the page | state |
|---|---|---|---|
| `Common/CellForm` | `constants` | step 1 (a) to (e) | proved here |
| `Common/CellForm` | `splitting` | steps 1 (f), (g) and 2 | proved here |
| `Common/CellForm` | `rows` | step 3 | proved here |
| `Common/CellForm` | `remainder` | step 4 | proved here |
| `Common/CellForm` | `own_terms` | step 5 | proved here |
| `Common/CellForm` | `potential_tails` | step 6 | proved here |
| `Common/CellForm` | `different_blocks` | step 7 | proved here |
| `Common/CellForm` | `rows_and_blocks` | step 8 | proved here |
| `Common/CellForm` | `band_labels` | step 9 | proved here |
| `Common/CellForm` | `off_labels` | step 10 | proved here |
| `Common/CellForm` | `model_errors` | step 11 | proved here |
| `Common/CellForm` | `holds` | step 12 | proved here |
| `Common/CellForm` | `leaves_below_form` | steps 0 and 13, the theorem | proved here |
| `Common/ExteriorForm` | `sum_of_cells` | step 1, conclusion (a) | proved here |
| `Common/ExteriorForm` | `single_labels` | step 2, conclusion (b) | proved here |
| `Common/ExteriorForm` | `tested_labels` | step 3 | proved here |
| `Common/ExteriorForm` | `square_inequality` | step 4 | proved here |
| `Common/ExteriorForm` | `zero_labels` | step 5 | proved here |
| `Common/ExteriorForm` | `outside_nonneg` | the theorem | proved here |
| `Common/Lengths` | `radii_pay` | section 1 | proved here |
| `Common/Lengths` | `nodes` | section 2, the cells of the grid and the nodes | proved here |
| `Common/Lengths` | `interpolated_weights` | section 2, the errors of the interpolated weights | proved here |
| `Common/Lengths` | `ball_sizes` | section 3 | proved here |
| `Common/Lengths` | `basis_tables` | section 4, basis functions, derivatives, tables with their radii | proved here |
| `Common/Lengths` | `values_of_one_key` | section 4, the jets and the slots | proved here |
| `Common/Lengths` | `rows` | section 5, the table | proved here |
| `Common/Lengths` | `lengths_suffice` | section 5, the result, and section 7 | proved here |

**Problems found by the script:** Lean file without a source file, and no Lean file of its folder needs it: 18; theorem without a definition of the function in the same file or in a helper file: 10; contract of a function that is in no list and on no page: 7.

Program: not given in this run; checksum and line numbers were not tested.

## adjoint/adjoint_defect.py

| function | lines | kind | Lean theorem | state | points not in Lean, on the page | supporting files |
|---|---|---|---|---|---|---|
| `AdjointFormulas.slots` | 45-125 | exact | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `plan_slots` | 175-203 | exact |  | page with a proof by hand, no Lean |  |  |
| `amplitudes` | 206-226 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls, RoundingProducts |
| `synthesis` | 236-257 | contract | yes | proved here |  | ArithModel, KitFloat, OutsideFactsV2, OutsideFactsV3, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |
| `cell_bounds` | 338-550 | contract | yes | proved here |  | ArithModel, KitFloat, OutsideFactsV2, OutsideFactsV3, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |
| `prepare` | 582-619 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `evaluate` | 622-654 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `dual_norm_bounds` | 662-685 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |

## adjoint/adjoint_stage.py

| function | lines | kind | Lean theorem | state | points not in Lean, on the page | supporting files |
|---|---|---|---|---|---|---|
| `inputs` | 51-99 | exact |  | page with a proof by hand, no Lean |  |  |
| `_decimal_up` | 124-129 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `_ball` | 132-137 | exact |  | page only |  |  |
| `_upper_sqrt` | 140-142 | exact |  | page only |  |  |
| `_upper_square` | 145-147 | exact |  | page only |  |  |
| `_midpoint_and_error` | 150-153 | contract | yes | proved here |  | none |
| `merge` | 156-244 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |

## adjoint/field_algebra.py

| function | lines | kind | Lean theorem | state | points not in Lean, on the page | supporting files |
|---|---|---|---|---|---|---|
| `advection_pair` | 10-21 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `square_norm` | 24-26 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `gradient_square` | 38-43 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `gradient_transpose` | 46-52 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |

## adjoint/norms.py

| function | lines | kind | Lean theorem | state | points not in Lean, on the page | supporting files |
|---|---|---|---|---|---|---|
| `gradient_frame` | 33-66 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `l3_bound` | 125-179 | contract | yes | proved here |  | ArithModel, KitFloat, OutsideFactsV2, OutsideFactsV3, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |
| `cell_norms` | 194-257 | contract | yes | proved here |  | ArithModel, KitFloat, OutsideFactsV2, OutsideFactsV3, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |
| `prepare` | 260-292 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `evaluate` | 295-324 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, OutsideFactsV2, OutsideFactsV3, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `norm_bounds` | 331-383 | contract | yes | proved here |  | ArithModel, KitFloat, OutsideFactsV2, OutsideFactsV3, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |

## adjoint/norms_stage.py

| function | lines | kind | Lean theorem | state | points not in Lean, on the page | supporting files |
|---|---|---|---|---|---|---|
| `inputs` | 27-64 | exact |  | page with a proof by hand, no Lean |  |  |
| `_decimal_up` | 96-99 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `merge` | 102-137 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, OutsideFactsV2, OutsideFactsV3, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |

## adjoint/second_model.py

| function | lines | kind | Lean theorem | state | points not in Lean, on the page | supporting files |
|---|---|---|---|---|---|---|
| `difference` | 47-65 | exact |  | page with a proof by hand, no Lean |  |  |
| `_integrand_degree` | 80-93 | part, with a section |  | page with a proof by hand, no Lean |  |  |
| `_cell` | 110-145 | contract | yes | proved here |  | ArithModel, KitFloat, OutsideFactsV2, OutsideFactsV3, Rnd01Main, Rnd03Main, Rnd04Main, Rnd05Main, Rnd09Main, Rnd10Main, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd39Aux3, Rnd4aDefsA, RoundingBalls, RoundingProducts |
| `_upper_decimal` | 152-154 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `second_model_distance` | 157-235 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, OutsideFactsV2, OutsideFactsV3, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |

## arith/backends.py

| function | lines | kind | Lean theorem | state | points not in Lean, on the page | supporting files |
|---|---|---|---|---|---|---|
| `BallBackend.table` | 186-213 | contract | yes | proved here |  | ArithModel, KitFloat, OutsideFactsV2, OutsideFactsV3, OutsideFactsV4, OutsideFactsV5, Rnd01Main, Rnd18Main, Rnd1bA, Rnd1bDefsA, Rnd2aDefsA, Rnd31Main, Rnd39Aux1, Rnd4aDefsA, Rnd5aDefsA, RoundingBalls, RoundingProducts |
| `BallBackend.scale` | 220-226 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd01Main, Rnd04Main, Rnd05Main, Rnd09Main, Rnd10Main, Rnd19Main, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |
| `BallBackend.evaluate` | 228-229 | contract | yes | proved here except for points not in Lean | 1 marked as not in Lean | ArithModel, KitFloat, Rnd01Main, Rnd04Main, Rnd09Main, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |
| `BallBackend.product` | 239-242 | contract | yes | proved here |  | ArithModel, JoinSec5B, KitFloat, LapRnd106Main, Rnd01Main, Rnd04Main, Rnd18Main, Rnd1bDefsA, Rnd2aA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls, RoundingProducts |
| `BallBackend.product_nt` | 247-287 | contract | yes | one step in Lean, rest by hand; points not in Lean | 1 marked as not in Lean | ArithModel, JoinSec5B, KitFloat, LapRnd106Main, Rnd01Main, Rnd04Main, Rnd18Main, Rnd1bDefsA, Rnd2aA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls, RoundingProducts |
| `BallBackend.mm` | 292-297 | contract | yes | proved here except for points not in Lean | 1 marked as not in Lean | ArithModel, JoinSec5B, KitFloat, LapRnd106Main, Rnd01Main, Rnd04Main, Rnd05Main, Rnd09Main, Rnd10Main, Rnd18Main, Rnd1bDefsA, Rnd20Main, Rnd21Main, Rnd25Main, Rnd2aA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls, RoundingProducts |
| `BallBackend.hm` | 299-309 | contract | yes | proved here except for points not in Lean | 1 marked as not in Lean | ArithModel, JoinSec5B, KitFloat, LapRnd106Main, Rnd01Main, Rnd04Main, Rnd05Main, Rnd09Main, Rnd10Main, Rnd18Main, Rnd1bDefsA, Rnd20Main, Rnd21Main, Rnd25Main, Rnd2aA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls, RoundingProducts |
| `BallBackend.accumulate` | 316-318 | contract | yes | proved here except for points not in Lean | 1 marked as not in Lean | ArithModel, KitFloat, Rnd01Main, Rnd03Main, Rnd04Main, Rnd05Main, Rnd09Main, Rnd10Main, Rnd19Main, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd39Aux3, Rnd4aDefsA, RoundingBalls, RoundingProducts |
| `BallBackend.adjoint` | 323-324 | exact | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |
| `BallBackend.add_into` | 338-344 | contract | yes | proved here except for points not in Lean | 1 marked as not in Lean | ArithModel, KitFloat, Rnd01Main, Rnd04Main, Rnd09Main, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |

## arith/balls.py

| function | lines | kind | Lean theorem | state | points not in Lean, on the page | supporting files |
|---|---|---|---|---|---|---|
| `Exact.zero` | 122-123 | exact |  | page only |  |  |
| `Exact._sum` | 125-130 | exact |  | page only |  |  |
| `Exact.__add__` | 132-136 | exact |  | page only |  |  |
| `Exact.__sub__` | 140-144 | exact |  | page only |  |  |
| `Exact.__rsub__` | 146-150 | exact |  | page only |  |  |
| `Exact.__mul__` | 152-160 | exact |  | page only |  |  |
| `Exact.inv` | 164-168 | exact |  | page only |  |  |
| `Exact.__truediv__` | 170-174 | exact |  | page only |  |  |
| `Exact.__rtruediv__` | 176-179 | exact |  | page only |  |  |
| `Exact.__neg__` | 181-182 | exact |  | page only |  |  |
| `Exact.conj` | 184-185 | exact |  | page only |  |  |
| `Exact.__pow__` | 191-194 | exact |  | page only |  |  |
| `rational_to_ball` | 203-220 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd01Main, Rnd19Main, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |
| `Ball.from_data` | 269-284 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, LapRnd32Main, OutsideFactsV5, Rnd01Main, Rnd03Main, Rnd18Main, Rnd1bA, Rnd1bDefsA, Rnd2aDefsA, Rnd31Main, Rnd39Aux1, Rnd4aDefsA, RoundingBalls, RoundingProducts |
| `Ball.__neg__` | 348-351 | exact |  | page only |  |  |
| `Ball.conj` | 353-354 | exact |  | page only |  |  |
| `Ball.real` | 357-358 | exact |  | page only |  |  |
| `Ball.imag` | 361-362 | exact |  | page only |  |  |
| `Ball.inv` | 364-366 | exact |  | page only |  |  |
| `Ball.__add__` | 372-381 | exact |  | page only |  |  |
| `Ball.__sub__` | 385-388 | exact |  | page only |  |  |
| `Ball.__rsub__` | 390-393 | exact |  | page only |  |  |
| `Ball.__mul__` | 395-412 | exact |  | page only |  |  |
| `Ball.__truediv__` | 416-420 | exact |  | page only |  |  |
| `Ball.__rtruediv__` | 422-425 | exact |  | page only |  |  |
| `Ball.__pow__` | 427-433 | exact |  | page only |  |  |
| `FusedKernel.__init__` | 514-624 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, Rnd01Main, Rnd19Main, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |
| `band_apply` | 767-790 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, Rnd01Main, Rnd1bDefsA, Rnd21Main, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls, RoundingProducts |
| `ball_product` | 831-842 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd01Main, Rnd18Main, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls, RoundingProducts |
| `ball_product_sharp` | 863-888 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd01Main, Rnd18Main, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls, RoundingProducts |
| `_short_constant` | 895-897 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd01Main, Rnd1bDefsA, Rnd21Main, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls, RoundingProducts |
| `accumulate` | 1156-1181 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, Rnd01Main, Rnd19Main, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |
| `ball_of_pair` | 1184-1194 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |

## arith/fma_products.py

| function | lines | kind | Lean theorem | state | points not in Lean, on the page | supporting files |
|---|---|---|---|---|---|---|
| `split_of_inner` | 47-61 | exact | yes | proved here |  | none |

## arith/front.py

| function | lines | kind | Lean theorem | state | points not in Lean, on the page | supporting files |
|---|---|---|---|---|---|---|
| `_Front.update` | 153-169 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, LapRnd121Sums, Rnd117Main, Rnd1bDefsA, Rnd2aDefsA, Rnd2aDefsB, Rnd4aDefsA, RoundingBalls |
| `_Front.diagonal_block` | 186-217 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, LapRnd118F, Rnd101Main, Rnd111Main, Rnd1bDefsA, Rnd2aA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `_Front.panel` | 219-238 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, LapRnd118F, Rnd101Main, Rnd111Main, Rnd1bDefsA, Rnd2aA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `_Front.columns` | 240-255 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, LapRnd121Sums, Rnd1bDefsA, Rnd2aDefsA, Rnd2aDefsB, Rnd4aDefsA, RoundingBalls |
| `eliminate_front` | 258-418 | contract | yes | proved here |  | ArithModel, JoinSec5B, KitFloat, LapRnd118A, LapRnd118B, LapRnd118C, LapRnd118D, LapRnd118E, LapRnd118F, LapRnd118G, LapRnd118H, LapRnd118I, LapRnd118J, LapRnd118Main, LapRnd119Form, LapRnd119Main, LapRnd121Asm, LapRnd121Float, LapRnd147Aux1, LapRnd147Aux3, OutsideFactsV2, OutsideFactsV3, OutsideFactsV4, OutsideFactsV5, Rnd01Main, Rnd03Main, Rnd04Main, Rnd100Main, Rnd101Main, Rnd102Main, Rnd103Main, Rnd107Main, Rnd108Main, Rnd109Main, Rnd111Main, Rnd112Main, Rnd113Main, Rnd115Main, Rnd116Main, Rnd117Main, Rnd141Aux, Rnd1bDefsA, Rnd205Main, Rnd2aA, Rnd2aB, Rnd2aDefsA, Rnd2aDefsB, Rnd2aDefsB2, Rnd2aDefsC, Rnd39Aux1, Rnd4aDefsA, RoundingBalls, RoundingProducts |
| `gram_lower_bound` | 421-452 | contract | yes | proved here |  | ArithModel, CntNoBreakdown, CrtFreeBridge, JoinSec5B, KitFloat, LapRnd118C, LapRnd118I, LapRnd121Asm, LapRnd136Main, OutsideFactsV2, OutsideFactsV3, OutsideFactsV4, OutsideFactsV5, Rnd01Main, Rnd03Main, Rnd04Main, Rnd100Main, Rnd101Main, Rnd102Main, Rnd107Main, Rnd108Main, Rnd109Main, Rnd110Free, Rnd111Main, Rnd112Main, Rnd141Aux, Rnd141Free, Rnd1bDefsA, Rnd205Main, Rnd2aA, Rnd2aDefsA, Rnd2aDefsB, Rnd2bA, Rnd2bDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls, RoundingProducts |
| `form_below_ball` | 455-480 | contract | yes | proved here |  | ArithModel, CntNoBreakdown, KitFloat, LapRnd118F, LapRnd119Main, LapRnd121Asm, LapRnd147Aux1, LapRnd147Aux3, OutsideFactsV2, OutsideFactsV3, OutsideFactsV4, OutsideFactsV5, Rnd01Main, Rnd04Main, Rnd101Main, Rnd111Main, Rnd112Main, Rnd140NoBreakdown, Rnd141Aux, Rnd1bDefsA, Rnd205Main, Rnd2aA, Rnd2aDefsA, Rnd2aDefsB, Rnd2bA, Rnd2bDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |

## arith/kernels/balls.cuh

| function | lines | kind | Lean theorem | state | points not in Lean, on the page | supporting files |
|---|---|---|---|---|---|---|
| `pair_sum` | 14-20 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd01Main, Rnd04Main, Rnd09Main, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `pair_prod` | 23-30 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd01Main, Rnd05Main, Rnd10Main, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `pair_fma_unnormalised` | 33-39 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd01Main, Rnd04Main, Rnd05Main, Rnd10Main, Rnd1bDefsA, Rnd20Main, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls, RoundingProducts |
| `mag_R` | 44-44 | exact | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `mag_C` | 45-45 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `mid_bound` | 48-48 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `ball_bound_R` | 51-51 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |
| `ball_neg_R` | 56-56 | exact | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |
| `ball_neg_C` | 57-57 | exact | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |
| `ball_conj_C` | 60-60 | exact | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |
| `ball_times_i_R` | 63-63 | exact | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |
| `ball_times_i_C` | 64-64 | exact | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |
| `ball_re_C` | 67-67 | exact | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |
| `ball_im` | 68-68 | exact | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |
| `ball_add_RR` | 86-92 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd01Main, Rnd04Main, Rnd09Main, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |
| `ball_add_CC` | 94-101 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd01Main, Rnd04Main, Rnd09Main, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `ball_add_CR` | 104-110 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd01Main, Rnd04Main, Rnd09Main, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |
| `product_radius` | 118-123 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `ball_mul_RR` | 125-133 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd01Main, Rnd04Main, Rnd05Main, Rnd10Main, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |
| `ball_mul_CR` | 135-145 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd01Main, Rnd04Main, Rnd05Main, Rnd10Main, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |
| `ball_mul_CC` | 150-162 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd01Main, Rnd04Main, Rnd05Main, Rnd09Main, Rnd10Main, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |
| `scaled_low_part` | 168-175 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `ball_scale2_R` | 177-184 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd01Main, Rnd03Main, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd39Aux3, Rnd4aDefsA, RoundingBalls |
| `ball_scale2_C` | 186-195 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd01Main, Rnd03Main, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd39Aux3, Rnd4aDefsA, RoundingBalls |
| `ball_inv` | 201-212 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd01Main, Rnd04Main, Rnd05Main, Rnd09Main, Rnd10Main, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |
| `ball_widen` | 218-222 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `band_kernel` | 281-334 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd01Main, Rnd04Main, Rnd05Main, Rnd10Main, Rnd1bDefsA, Rnd20Main, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls, RoundingProducts |
| `short_product_columns` | 394-411 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd01Main, Rnd04Main, Rnd05Main, Rnd10Main, Rnd1bDefsA, Rnd20Main, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls, RoundingProducts |
| `accumulate_kernel` | 445-464 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd01Main, Rnd03Main, Rnd04Main, Rnd05Main, Rnd09Main, Rnd10Main, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd39Aux3, Rnd4aDefsA, RoundingBalls |

## arith/kernels/exact_arith.cuh

| function | lines | kind | Lean theorem | state | points not in Lean, on the page | supporting files |
|---|---|---|---|---|---|---|
| `add_rn` | 18-18 | rounded operation |  | page with a proof by hand, no Lean |  |  |
| `sub_rn` | 19-19 | rounded operation |  | page with a proof by hand, no Lean |  |  |
| `mul_rn` | 20-20 | rounded operation |  | page with a proof by hand, no Lean |  |  |
| `fma_rn` | 21-21 | rounded operation |  | page with a proof by hand, no Lean |  |  |
| `add_ru` | 22-22 | rounded operation |  | page with a proof by hand, no Lean |  |  |
| `mul_ru` | 23-23 | rounded operation |  | page with a proof by hand, no Lean |  |  |
| `fma_ru` | 24-24 | rounded operation |  | page with a proof by hand, no Lean |  |  |
| `pow2i` | 27-27 | exact |  | page only |  |  |
| `plus_infinity` | 29-29 | exact |  | read |  |  |
| `sum_exact` | 33-41 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd01Main, Rnd04Main, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `sum_exact_ordered` | 44-50 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd01Main, Rnd04Main, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `prod_exact` | 53-59 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd01Main, Rnd05Main, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `warp_sum_ru` | 63-68 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `block_sum_ru` | 72-84 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |

## arith/kernels/fma_product.cu

| function | lines | kind | Lean theorem | state | points not in Lean, on the page | supporting files |
|---|---|---|---|---|---|---|
| `piece_chain` | 60-150 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |
| `sum_of_pieces` | 153-162 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `fma_product` | 182-212 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |

## arith/kernels/front_kernels.cuh

| function | lines | kind | Lean theorem | state | points not in Lean, on the page | supporting files |
|---|---|---|---|---|---|---|
| `add_rd` | 16-16 | rounded operation | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `abs_sums_kernel` | 439-485 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |
| `sum_parts_ru_kernel` | 488-497 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |
| `fk_abs_sums` | 499-518 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |
| `diag_add_kernel` | 524-538 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd01Main, Rnd04Main, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `scale_pow2_kernel` | 601-633 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |

## arith/kernels/residue_product.cu

| function | lines | kind | Lean theorem | state | points not in Lean, on the page | supporting files |
|---|---|---|---|---|---|---|
| `nearest_int128` | 49-60 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `emit_residues` | 86-123 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `accumulate_digits` | 146-180 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `crt_finish` | 186-218 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd01Main, Rnd04Main, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `row_square_sum` | 224-237 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `store_row_norm` | 241-257 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `row_norms_by_warp` | 260-274 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `row_norms_by_block` | 277-289 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `row_rests` | 292-313 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `row_integers` | 330-380 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `crt_entries` | 399-439 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd01Main, Rnd04Main, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |

## arith/kernels/short_products.cuh

| function | lines | kind | Lean theorem | state | points not in Lean, on the page | supporting files |
|---|---|---|---|---|---|---|
| `tile_product` | 100-310 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd01Main, Rnd04Main, Rnd09Main, Rnd1bDefsA, Rnd25Main, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls, RoundingProducts |

## arith/range_monitor_numpy.py

| function | lines | kind | Lean theorem | state | points not in Lean, on the page | supporting files |
|---|---|---|---|---|---|---|
| `_examine` | 79-98 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `_sum_of_products` | 129-139 | contract | yes | proved here |  | ArithModel, KitFloat, OutsideFactsV2, OutsideFactsV3, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |

## arith/range_monitor_torch.py

| function | lines | kind | Lean theorem | state | points not in Lean, on the page | supporting files |
|---|---|---|---|---|---|---|
| `_DispatchMonitor.__torch_dispatch__` | 376-395 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, OutsideFactsV2, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `_exact_value_nonzero` | 410-423 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `_product_like` | 426-441 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, OutsideFactsV2, OutsideFactsV3, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |

## arith/residue_product.py

| function | lines | kind | Lean theorem | state | points not in Lean, on the page | supporting files |
|---|---|---|---|---|---|---|
| `ceil_div` | 32-33 | exact |  | page only |  |  |
| `coprime_descending` | 36-44 | exact |  | page only |  |  |
| `has_root_of_minus_one` | 47-48 | exact |  | page only |  |  |
| `prefix_product` | 56-60 | exact |  | page only |  |  |
| `choose_moduli` | 63-82 | exact | yes | proved here |  | ArithModel, Part2Links, Rnd2aDefsA |
| `square_root_of_minus_one` | 121-122 | exact | yes | proved here |  | Rnd2aDefsA |
| `ModuliPlan.__init__` | 128-147 | exact |  | page only |  |  |
| `ModuliPlan.digits` | 149-152 | exact | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `ModuliPlan.device_struct` | 154-199 | exact |  | page only |  |  |
| `ModuliPlan.channel_table` | 201-206 | exact |  | page only |  |  |
| `residue_products` | 286-318 | contract | yes | proved here |  | LapRnd106Main, Rnd2aDefsA |
| `exact_pow2` | 321-329 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `to_integers` | 368-413 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `modular_tile` | 416-440 | contract | yes | one step in Lean, rest by hand |  | LapRnd106Main, Rnd2aA, Rnd2aDefsA |
| `crt_tile` | 443-464 | contract | yes | proved here |  | ArithModel, KitFloat, LapRnd106Main, Rnd01Main, Rnd04Main, Rnd1bDefsA, Rnd2aA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `product_of_integers` | 467-496 | contract | yes | proved here |  | ArithModel, KitFloat, LapRnd106Main, Rnd01Main, Rnd04Main, Rnd1bDefsA, Rnd2aA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `error_bound` | 536-545 | contract | yes | proved here except for points not in Lean | 1 marked as not in Lean | ArithModel, JoinSec5B, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls, RoundingProducts |

## assembly/final_map.py

| function | lines | kind | Lean theorem | state | points not in Lean, on the page | supporting files |
|---|---|---|---|---|---|---|
| `representative` | 25-29 | exact |  | page only |  |  |
| `plane_sign` | 32-39 | exact |  | page with a proof by hand, no Lean |  |  |
| `_real_parts` | 46-50 | exact |  | page only |  |  |
| `Identification.datum` | 94-102 | exact |  | page with a proof by hand, no Lean |  |  |
| `Identification._column_parts` | 113-116 | exact |  | page only |  |  |
| `check_identification` | 228-325 | exact |  | page with a proof by hand, no Lean |  |  |
| `plane_credits` | 352-367 | exact |  | page with a proof by hand, no Lean |  |  |

## assembly/final_system.py

| function | lines | kind | Lean theorem | state | points not in Lean, on the page | supporting files |
|---|---|---|---|---|---|---|
| `real_form` | 58-197 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |
| `_negative` | 318-320 | exact |  | page only |  |  |
| `FinalSystem.count` | 589-596 | exact |  | page only |  |  |
| `outcome` | 607-617 | exact |  | page only |  |  |
| `sweep_phase` | 641-717 | contract | yes | one step in Lean, rest by hand |  | none |

## assembly/index_checks.py

| function | lines | kind | Lean theorem | state | points not in Lean, on the page | supporting files |
|---|---|---|---|---|---|---|
| `IndexState.check_block_options` | 708-781 | exact |  | page with a proof by hand, no Lean |  |  |
| `IndexState.check_summaries_shares` | 948-997 | exact |  | page with a proof by hand, no Lean |  |  |
| `IndexState.check_summaries_closed` | 999-1054 | exact |  | page with a proof by hand, no Lean |  |  |
| `IndexState.check_summaries_tau` | 1066-1084 | exact |  | page with a proof by hand, no Lean |  |  |
| `IndexState.check_summaries_w_alpha` | 1150-1168 | exact |  | page with a proof by hand, no Lean |  |  |
| `IndexState.check_keys` | 1280-1378 | exact |  | page with a proof by hand, no Lean |  |  |
| `IndexState.check_final_scale` | 1430-1441 | exact |  | page only |  |  |
| `IndexState.check_partner_credit` | 1443-1543 | part, with a section |  | page with a proof by hand, no Lean |  |  |
| `IndexState.check_count` | 1569-1581 | exact |  | page only |  |  |

## assembly/label_cover.py

| function | lines | kind | Lean theorem | state | points not in Lean, on the page | supporting files |
|---|---|---|---|---|---|---|
| `_exterior_shape` | 59-74 | exact |  | page with a proof by hand, no Lean |  |  |
| `uncovered` | 77-162 | exact |  | page with a proof by hand, no Lean |  |  |

## assembly/skeleton.py

| function | lines | kind | Lean theorem | state | points not in Lean, on the page | supporting files |
|---|---|---|---|---|---|---|
| `flip_sign` | 45-55 | exact |  | page only |  |  |
| `SkeletonBooking.unit_box` | 143-147 | exact |  | page only |  |  |
| `SkeletonBooking.check_cover` | 156-164 | exact |  | page with a proof by hand, no Lean |  |  |
| `SkeletonBooking.check_degrees` | 207-213 | exact |  | page only |  |  |
| `SkeletonBooking._is_down_set` | 452-470 | exact |  | page only |  |  |
| `SkeletonBooking.check_exterior_constant` | 492-511 | exact |  | page only |  |  |

## bounds/arb_tables.py

| function | lines | kind | Lean theorem | state | points not in Lean, on the page | supporting files |
|---|---|---|---|---|---|---|
| `ball_pair` | 16-21 | contract | yes | proved here |  | ArithModel, KitFloat, OutsideFactsV5, Rnd01Main, Rnd18Main, Rnd1bA, Rnd1bDefsA, Rnd2aDefsA, Rnd31Main, Rnd39Aux1, Rnd4aDefsA, RoundingBalls, RoundingProducts |
| `band_table` | 30-40 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, LapRnd32Main, OutsideFactsV5, Rnd01Main, Rnd03Main, Rnd18Main, Rnd1bA, Rnd1bDefsA, Rnd2aDefsA, Rnd31Main, Rnd39Aux1, Rnd4aDefsA, RoundingBalls, RoundingProducts |

## bounds/bernstein.py

| function | lines | kind | Lean theorem | state | points not in Lean, on the page | supporting files |
|---|---|---|---|---|---|---|
| `MidRad.__add__` | 57-61 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `MidRad.__mul__` | 71-76 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `MidRad.upper` | 90-92 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `_from_balls` | 99-108 | part, with a section |  | page with a proof by hand, no Lean |  |  |
| `blossom` | 128-138 | exact |  | page with a proof by hand, no Lean |  |  |
| `bezier_extraction` | 141-153 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `differenced_coefficients` | 156-168 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `cell_ball` | 171-174 | part, with a section |  | page only |  |  |
| `cell_ranges` | 177-180 | part, with a section |  | page only |  |  |
| `SplineCells.__init__` | 186-206 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `bernstein_hull` | 217-237 | contract | yes | proved here |  | ArithModel, KitFloat, OutsideFactsV2, OutsideFactsV3, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |

## bounds/cell_polynomials.py

| function | lines | kind | Lean theorem | state | points not in Lean, on the page | supporting files |
|---|---|---|---|---|---|---|
| `amplitude_expressions` | 40-60 | exact |  | page only |  |  |
| `chebyshev_zeros` | 63-65 | exact |  | page only |  |  |
| `affine_node` | 68-71 | exact |  | page only |  |  |
| `ChebyshevGrid.prefactor` | 104-121 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `counted_degrees` | 149-166 | exact |  | page with a proof by hand, no Lean |  |  |
| `node_amplitudes` | 169-193 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |
| `chebyshev_transform` | 196-206 | contract | yes | proved here |  | ArithModel, KitFloat, LapRnd510Main, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, Rnd6aDefsA, RoundingBalls |
| `functions_on_cells` | 209-220 | exact |  | page only |  |  |
| `mode_on_box` | 310-365 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, Rnd6aDefsA, RoundingBalls |
| `cell_entry` | 368-387 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `range_summary` | 425-475 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |

## bounds/cylinder_jets.py

| function | lines | kind | Lean theorem | state | points not in Lean, on the page | supporting files |
|---|---|---|---|---|---|---|
| `RhoJets.times_x` | 32-34 | exact |  | page only |  |  |
| `RhoJets.times_q` | 36-39 | exact |  | page only |  |  |
| `RhoJets.times_r_power` | 41-45 | exact |  | page only |  |  |
| `RhoJets.scaled` | 55-57 | exact |  | page only |  |  |
| `CylinderCalculus.__init__` | 63-68 | exact |  | page only |  |  |
| `CylinderCalculus.add` | 70-77 | exact |  | page only |  |  |
| `CylinderCalculus.d_rho` | 79-83 | exact |  | page only |  |  |
| `CylinderCalculus.d_z` | 85-87 | exact |  | page only |  |  |
| `CylinderCalculus.gradient` | 89-96 | exact |  | page with a proof by hand, no Lean |  |  |
| `CylinderCalculus.value` | 98-103 | exact |  | page only |  |  |

## bounds/second_model_state.py

| function | lines | kind | Lean theorem | state | points not in Lean, on the page | supporting files |
|---|---|---|---|---|---|---|
| `_vanishing_rows` | 60-65 | exact |  | page only |  |  |
| `read_second_model` | 68-137 | exact |  | page with a proof by hand, no Lean |  |  |

## bounds/second_model_summary.py

| function | lines | kind | Lean theorem | state | points not in Lean, on the page | supporting files |
|---|---|---|---|---|---|---|
| `second_model_suprema` | 28-51 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |

## bounds/second_model_suprema.py

| function | lines | kind | Lean theorem | state | points not in Lean, on the page | supporting files |
|---|---|---|---|---|---|---|
| `_up` | 56-57 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `ellipse_arcs` | 64-74 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `bernstein_radius` | 77-82 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `_floor_at_zero` | 85-88 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `t_bounds` | 91-137 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `theta_bounds` | 140-171 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `power_bound` | 174-178 | part, with a section |  | page with a proof by hand, no Lean |  |  |
| `chebyshev_values` | 181-187 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `chebyshev_zeros` | 190-193 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `extreme_eigenvalues` | 196-213 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `_Cell.__init__` | 225-243 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `_sub_cell_suprema` | 249-725 | contract | yes | one step in Lean, rest by hand |  | ArithModel, ChebyshevSeries, KitFloat, OutsideFactsV2, OutsideFactsV3, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls, Sampling, SamplingS0, SamplingS0Alternate, SamplingS0Compare, SamplingS0Zeros, SamplingS1Cos, Sup04Main, Sup46aMain, SupSampling |
| `suprema_of_rows` | 740-803 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |

## bounds/traced_modes.py

| function | lines | kind | Lean theorem | state | points not in Lean, on the page | supporting files |
|---|---|---|---|---|---|---|
| `BoxPoly.__add__` | 62-66 | exact |  | page only |  |  |
| `BoxPoly.__mul__` | 79-85 | exact |  | page only |  |  |
| `join_degrees` | 103-114 | exact |  | page with a proof by hand, no Lean |  |  |
| `count_degree` | 117-146 | exact |  | page with a proof by hand, no Lean |  |  |
| `leaf_degrees` | 149-174 | exact |  | page with a proof by hand, no Lean |  |  |
| `bspline_jets` | 181-211 | exact |  | page with a proof by hand, no Lean |  |  |
| `TileGrid.__init__` | 237-265 | exact |  | page with a proof by hand, no Lean |  |  |
| `TileGrid.band` | 288-340 | exact |  | page with a proof by hand, no Lean |  |  |
| `_twisted` | 399-412 | exact |  | page only |  |  |
| `mode_components` | 441-480 | exact |  | page with a proof by hand, no Lean |  |  |

## cells/band_closing.py

| function | lines | kind | Lean theorem | state | points not in Lean, on the page | supporting files |
|---|---|---|---|---|---|---|
| `_largest_line_sum` | 31-37 | contract | yes | proved here |  | ArithModel, KitFloat, OutsideFactsV2, OutsideFactsV3, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |
| `closing_factor` | 40-52 | contract | yes | proved here |  | ArithModel, JoinSec5B, KitFloat, LapRnd106Main, OutsideFactsV2, OutsideFactsV3, Rnd01Main, Rnd04Main, Rnd05Main, Rnd09Main, Rnd10Main, Rnd18Main, Rnd1bDefsA, Rnd20Main, Rnd21Main, Rnd25Main, Rnd2aA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls, RoundingProducts |
| `closing_factor_lazy` | 55-65 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, OutsideFactsV2, OutsideFactsV3, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |
| `BandTerms.band_terms` | 73-197 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd01Main, Rnd04Main, Rnd09Main, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |
| `BandTerms._band_port_terms` | 199-272 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `Closings.close_sources` | 433-530 | contract | yes | proved here |  | ArithModel, KitFloat, OutsideFactsV2, OutsideFactsV3, Rnd01Main, Rnd04Main, Rnd05Main, Rnd09Main, Rnd10Main, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |
| `Closings.ports_times` | 532-546 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd01Main, Rnd04Main, Rnd09Main, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |

## cells/block_leaves.py

| function | lines | kind | Lean theorem | state | points not in Lean, on the page | supporting files |
|---|---|---|---|---|---|---|
| `merged` | 131-150 | exact |  | page with a proof by hand, no Lean |  |  |
| `common_part` | 153-184 | exact |  | page with a proof by hand, no Lean |  |  |
| `CellLeaves.run` | 256-442 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |

## cells/block_zero.py

| function | lines | kind | Lean theorem | state | points not in Lean, on the page | supporting files |
|---|---|---|---|---|---|---|
| `plane_sign` | 31-39 | exact |  | page only |  |  |
| `half_lattice` | 42-46 | exact |  | page only |  |  |
| `hermitian` | 73-76 | exact |  | page only |  |  |
| `scaled_sum` | 86-104 | contract | yes | proved here |  | ArithModel, KitFloat, LapRnd147Aux1, Rnd01Main, Rnd04Main, Rnd09Main, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |
| `add_real_form` | 154-172 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `schur_loss` | 175-184 | contract | yes | proved here |  | ArithModel, KitFloat, LapRnd147Aux1, Rnd01Main, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |
| `subtract_loss` | 187-194 | contract | yes | proved here |  | ArithModel, KitFloat, LapRnd147Aux1, LapRnd147Aux3, Rnd01Main, Rnd04Main, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |
| `congruence_pair` | 202-243 | contract | yes | proved here |  | ArithModel, CntNoBreakdown, KitFloat, LapRnd118F, LapRnd119Main, LapRnd121Asm, LapRnd147Aux1, LapRnd147Aux3, OutsideFactsV2, OutsideFactsV3, OutsideFactsV4, OutsideFactsV5, Rnd01Main, Rnd04Main, Rnd101Main, Rnd111Main, Rnd112Main, Rnd140NoBreakdown, Rnd141Aux, Rnd1bDefsA, Rnd205Main, Rnd2aA, Rnd2aDefsA, Rnd2aDefsB, Rnd2bA, Rnd2bDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |
| `RealBlockZero.real_leaf` | 442-462 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, LapRnd147Aux1, LapRnd147Aux3, Rnd01Main, Rnd04Main, Rnd09Main, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |

## cells/budgets.py

| function | lines | kind | Lean theorem | state | points not in Lean, on the page | supporting files |
|---|---|---|---|---|---|---|
| `raise_` | 18-20 | contract | yes | proved here |  | ArithModel, KitFloat, OutsideFactsV2, OutsideFactsV3, OutsideFactsV4, OutsideFactsV5, Rnd01Main, Rnd1bDefsA, Rnd204Main, Rnd2aDefsA, Rnd3aA, Rnd3aDefsA, Rnd4aDefsA, RoundingBalls |
| `top` | 23-26 | exact |  | page only |  |  |
| `low` | 29-32 | exact |  | page only |  |  |
| `lower_difference` | 35-37 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `tail_budgets` | 59-118 | contract | yes | proved here |  | ArithModel, KitFloat, LapRnd219Aux1, OutsideFactsV2, OutsideFactsV3, OutsideFactsV4, OutsideFactsV5, Rnd01Main, Rnd1bDefsA, Rnd201Main, Rnd204Main, Rnd2aDefsA, Rnd3aA, Rnd3aDefsA, Rnd4aDefsA, RoundingBalls |
| `band_weights` | 121-151 | contract | yes | proved here |  | ArithModel, KitFloat, LapRnd219Aux1, OutsideFactsV2, OutsideFactsV3, OutsideFactsV4, OutsideFactsV5, Rnd1bDefsA, Rnd201Main, Rnd2aDefsA, Rnd3aA, Rnd3aDefsA, Rnd4aDefsA, RoundingBalls |

## cells/cell_form.py

| function | lines | kind | Lean theorem | state | points not in Lean, on the page | supporting files |
|---|---|---|---|---|---|---|
| `_CellFormPart2.add_pair` | 177-197 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, Rnd01Main, Rnd04Main, Rnd09Main, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |
| `_CellFormPart2.subtract_square` | 216-255 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd01Main, Rnd04Main, Rnd09Main, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |
| `_CellFormPart2.lg_tables` | 263-275 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |
| `_CellFormPart2._substitution` | 353-365 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd01Main, Rnd04Main, Rnd09Main, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |
| `_CellFormPart2._prepare_modes` | 367-407 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, Rnd01Main, Rnd04Main, Rnd09Main, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |
| `_CellFormPart2._own_terms` | 409-450 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd01Main, Rnd04Main, Rnd09Main, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |
| `_CellFormPart2.xk_constant` | 457-490 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `_CellFormPart2._curl_pairing` | 492-499 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd01Main, Rnd04Main, Rnd09Main, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |
| `_CellFormPart3._own_and_cross_potentials` | 505-647 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, Rnd01Main, Rnd04Main, Rnd09Main, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |
| `_CellFormPart3._cross_port_columns` | 649-690 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, Rnd01Main, Rnd04Main, Rnd09Main, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |
| `_CellFormPart3._xk_diagonal` | 692-853 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |
| `_CellFormPart4.need` | 920-948 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, Rnd01Main, Rnd04Main, Rnd09Main, Rnd1bDefsA, Rnd25Main, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls, RoundingProducts |
| `_CellFormPart4.rows_against` | 973-983 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `_CellFormPart4.leak` | 985-998 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `_CellFormPart4.tail_terms` | 1000-1035 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd01Main, Rnd04Main, Rnd09Main, Rnd1bDefsA, Rnd25Main, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls, RoundingProducts |
| `_CellFormPart4._hold_columns` | 1037-1103 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, OutsideFactsV2, OutsideFactsV3, OutsideFactsV4, OutsideFactsV5, Rnd01Main, Rnd18Main, Rnd1bA, Rnd1bDefsA, Rnd2aDefsA, Rnd31Main, Rnd39Aux1, Rnd4aDefsA, Rnd5aDefsA, RoundingBalls, RoundingProducts |
| `_CellFormPart4.row_terms` | 1115-1180 | contract | yes | one step in Lean, rest by hand |  | ArithModel, JoinSec5B, KitFloat, LapRnd106Main, OutsideFactsV2, OutsideFactsV3, Rnd01Main, Rnd04Main, Rnd05Main, Rnd09Main, Rnd10Main, Rnd18Main, Rnd1bDefsA, Rnd20Main, Rnd21Main, Rnd25Main, Rnd2aA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls, RoundingProducts |
| `_CellFormPart4._row_terms_part_B` | 1182-1218 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, Rnd01Main, Rnd04Main, Rnd09Main, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |

## cells/cell_geometry.py

| function | lines | kind | Lean theorem | state | points not in Lean, on the page | supporting files |
|---|---|---|---|---|---|---|
| `_reference_tables` | 55-76 | exact |  | page only |  |  |
| `IntervalBasis.__init__` | 106-120 | exact |  | page only |  |  |
| `curl_of` | 123-126 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd01Main, Rnd04Main, Rnd09Main, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |
| `geometry` | 186-211 | contract | yes | one step in Lean, rest by hand |  | ArithModel, JoinSec5B, KitFloat, LapRnd106Main, OutsideFactsV2, OutsideFactsV3, OutsideFactsV4, OutsideFactsV5, Rnd01Main, Rnd04Main, Rnd05Main, Rnd09Main, Rnd10Main, Rnd18Main, Rnd1bA, Rnd1bDefsA, Rnd20Main, Rnd21Main, Rnd25Main, Rnd2aA, Rnd2aDefsA, Rnd31Main, Rnd39Aux1, Rnd4aDefsA, Rnd5aDefsA, RoundingBalls, RoundingProducts |
| `CellGeometry.on_r` | 263-268 | contract | yes | proved here |  | ArithModel, JoinSec5B, KitFloat, LapRnd106Main, OutsideFactsV2, OutsideFactsV3, OutsideFactsV4, OutsideFactsV5, Rnd01Main, Rnd04Main, Rnd05Main, Rnd09Main, Rnd10Main, Rnd18Main, Rnd1bA, Rnd1bDefsA, Rnd20Main, Rnd21Main, Rnd25Main, Rnd2aA, Rnd2aDefsA, Rnd31Main, Rnd39Aux1, Rnd4aDefsA, Rnd5aDefsA, RoundingBalls, RoundingProducts |
| `CellGeometry.on_z` | 270-277 | contract | yes | proved here |  | ArithModel, JoinSec5B, KitFloat, LapRnd106Main, OutsideFactsV2, OutsideFactsV3, OutsideFactsV4, OutsideFactsV5, Rnd01Main, Rnd04Main, Rnd05Main, Rnd09Main, Rnd10Main, Rnd18Main, Rnd1bA, Rnd1bDefsA, Rnd20Main, Rnd21Main, Rnd25Main, Rnd2aA, Rnd2aDefsA, Rnd31Main, Rnd39Aux1, Rnd4aDefsA, Rnd5aDefsA, RoundingBalls, RoundingProducts |
| `CellGeometry._construct_theta` | 288-560 | contract | yes | proved here |  | ArithModel, JoinSec5B, KitFloat, LapRnd106Main, OutsideFactsV2, OutsideFactsV3, OutsideFactsV4, OutsideFactsV5, Rnd01Main, Rnd04Main, Rnd05Main, Rnd09Main, Rnd10Main, Rnd18Main, Rnd19Main, Rnd1bA, Rnd1bDefsA, Rnd20Main, Rnd21Main, Rnd25Main, Rnd2aA, Rnd2aDefsA, Rnd31Main, Rnd39Aux1, Rnd4aDefsA, Rnd5aDefsA, RoundingBalls, RoundingProducts |
| `CellGeometry._scalar_forms` | 569-640 | contract | yes | proved here |  | ArithModel, JoinSec5B, KitFloat, LapRnd106Main, OutsideFactsV2, OutsideFactsV3, OutsideFactsV4, OutsideFactsV5, Rnd01Main, Rnd04Main, Rnd05Main, Rnd09Main, Rnd10Main, Rnd18Main, Rnd1bA, Rnd1bDefsA, Rnd20Main, Rnd21Main, Rnd25Main, Rnd2aA, Rnd2aDefsA, Rnd31Main, Rnd39Aux1, Rnd4aDefsA, Rnd5aDefsA, RoundingBalls, RoundingProducts |
| `CellGeometry._energies` | 648-691 | contract | yes | proved here |  | ArithModel, JoinSec5B, KitFloat, LapRnd106Main, OutsideFactsV2, OutsideFactsV3, OutsideFactsV4, OutsideFactsV5, Rnd01Main, Rnd04Main, Rnd05Main, Rnd09Main, Rnd10Main, Rnd18Main, Rnd19Main, Rnd1bA, Rnd1bDefsA, Rnd20Main, Rnd21Main, Rnd25Main, Rnd2aA, Rnd2aDefsA, Rnd31Main, Rnd39Aux1, Rnd4aDefsA, Rnd5aDefsA, RoundingBalls, RoundingProducts |
| `CellGeometry._tests` | 699-738 | contract | yes | proved here |  | ArithModel, KitFloat, OutsideFactsV2, OutsideFactsV3, OutsideFactsV4, OutsideFactsV5, Rnd01Main, Rnd04Main, Rnd05Main, Rnd09Main, Rnd10Main, Rnd18Main, Rnd19Main, Rnd1bA, Rnd1bDefsA, Rnd2aDefsA, Rnd31Main, Rnd39Aux1, Rnd4aDefsA, Rnd5aDefsA, RoundingBalls, RoundingProducts |
| `CellGeometry._own_rows` | 746-798 | contract | yes | proved here |  | ArithModel, JoinSec5B, KitFloat, LapRnd106Main, OutsideFactsV2, OutsideFactsV3, OutsideFactsV4, OutsideFactsV5, Rnd01Main, Rnd04Main, Rnd05Main, Rnd09Main, Rnd10Main, Rnd18Main, Rnd19Main, Rnd1bA, Rnd1bDefsA, Rnd20Main, Rnd21Main, Rnd25Main, Rnd2aA, Rnd2aDefsA, Rnd31Main, Rnd39Aux1, Rnd4aDefsA, Rnd5aDefsA, RoundingBalls, RoundingProducts |

## cells/charges.py

| function | lines | kind | Lean theorem | state | points not in Lean, on the page | supporting files |
|---|---|---|---|---|---|---|
| `upward` | 43-45 | contract | yes | proved here |  | ArithModel, KitFloat, OutsideFactsV2, OutsideFactsV3, OutsideFactsV4, OutsideFactsV5, Rnd1bDefsA, Rnd201Main, Rnd2aDefsA, Rnd3aA, Rnd3aDefsA, Rnd4aDefsA, RoundingBalls |
| `below` | 48-50 | contract | yes | proved here |  | ArithModel, KitFloat, OutsideFactsV2, OutsideFactsV3, OutsideFactsV4, OutsideFactsV5, Rnd1bDefsA, Rnd201Main, Rnd2aDefsA, Rnd3aA, Rnd3aDefsA, Rnd4aDefsA, RoundingBalls |
| `tail_perp` | 68-74 | contract | yes | proved here |  | ArithModel, KitFloat, LapRnd219Aux1, OutsideFactsV2, OutsideFactsV3, OutsideFactsV4, OutsideFactsV5, Rnd01Main, Rnd1bDefsA, Rnd201Main, Rnd2aDefsA, Rnd3aA, Rnd3aDefsA, Rnd4aDefsA, RoundingBalls |
| `RemainderCharges.__init__` | 119-169 | exact |  | page with a proof by hand, no Lean |  |  |
| `RemainderCharges.field_constants` | 240-258 | contract | yes | proved here |  | ArithModel, KitFloat, LapRnd219Aux1, OutsideFactsV2, OutsideFactsV3, OutsideFactsV4, OutsideFactsV5, Rnd01Main, Rnd1bDefsA, Rnd201Main, Rnd2aDefsA, Rnd3aA, Rnd3aDefsA, Rnd4aDefsA, RoundingBalls |
| `RemainderCharges.in_class_region` | 260-277 | exact |  | page only |  |  |
| `RemainderCharges.long_harmonic_terms` | 279-292 | contract | yes | proved here |  | ArithModel, KitFloat, LapRnd219Aux1, LapRnd219Main, OutsideFactsV2, OutsideFactsV3, OutsideFactsV4, OutsideFactsV5, Rnd01Main, Rnd1bDefsA, Rnd201Main, Rnd2aDefsA, Rnd3aA, Rnd3aB, Rnd3aDefsA, Rnd4aDefsA, RoundingBalls |
| `RemainderCharges._row_numbers` | 294-309 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, LapRnd219Aux1, OutsideFactsV2, OutsideFactsV3, OutsideFactsV4, OutsideFactsV5, Rnd01Main, Rnd1bDefsA, Rnd201Main, Rnd2aDefsA, Rnd3aA, Rnd3aDefsA, Rnd4aDefsA, RoundingBalls |
| `RemainderCharges.mode_charges` | 311-363 | contract | yes | proved here |  | ArithModel, KitFloat, LapRnd219Aux1, LapRnd219Main, OutsideFactsV2, OutsideFactsV3, OutsideFactsV4, OutsideFactsV5, Rnd01Main, Rnd04Main, Rnd1bDefsA, Rnd201Main, Rnd217Main, Rnd2aDefsA, Rnd3aA, Rnd3aB, Rnd3aDefsA, Rnd4aDefsA, RoundingBalls |
| `RemainderCharges.band_charges` | 365-376 | contract | yes | proved here |  | ArithModel, KitFloat, LapRnd219Aux1, LapRnd219Main, OutsideFactsV2, OutsideFactsV3, OutsideFactsV4, OutsideFactsV5, Rnd01Main, Rnd04Main, Rnd1bDefsA, Rnd201Main, Rnd217Main, Rnd218Main, Rnd2aDefsA, Rnd3aA, Rnd3aB, Rnd3aDefsA, Rnd4aDefsA, RoundingBalls |
| `RemainderCharges.deactivated_charges` | 392-406 | contract | yes | proved here |  | ArithModel, KitFloat, LapRnd219Aux1, LapRnd219Main, OutsideFactsV2, OutsideFactsV3, OutsideFactsV4, OutsideFactsV5, Rnd01Main, Rnd04Main, Rnd1bDefsA, Rnd201Main, Rnd217Main, Rnd2aDefsA, Rnd3aA, Rnd3aB, Rnd3aDefsA, Rnd4aDefsA, RoundingBalls |
| `RemainderCharges.global_coefficients` | 408-424 | exact |  | page only |  |  |

## cells/elimination.py

| function | lines | kind | Lean theorem | state | points not in Lean, on the page | supporting files |
|---|---|---|---|---|---|---|
| `_real_diagonal` | 25-28 | exact |  | page only |  |  |
| `_hermitian_lower` | 44-46 | exact |  | page only |  |  |
| `_entry_bound` | 49-51 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd2bDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |
| `_line_sums_bound` | 54-57 | contract | yes | proved here |  | ArithModel, KitFloat, OutsideFactsV2, OutsideFactsV3, Rnd1bDefsA, Rnd2aDefsA, Rnd2bDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |
| `eliminate_y` | 125-252 | contract | yes | proved here |  | ArithModel, CntNoBreakdown, JoinSec5B, KitFloat, LapRnd106Main, LapRnd118F, LapRnd119Main, LapRnd121Asm, LapRnd147Aux1, LapRnd147Aux3, OutsideFactsV2, OutsideFactsV3, OutsideFactsV4, OutsideFactsV5, Rnd01Main, Rnd03Main, Rnd04Main, Rnd05Main, Rnd09Main, Rnd101Main, Rnd10Main, Rnd111Main, Rnd112Main, Rnd140NoBreakdown, Rnd141Aux, Rnd18Main, Rnd19Main, Rnd1bDefsA, Rnd205Main, Rnd20Main, Rnd21Main, Rnd25Main, Rnd2aA, Rnd2aDefsA, Rnd2aDefsB, Rnd2bA, Rnd2bDefsA, Rnd39Aux1, Rnd39Aux3, Rnd4aDefsA, RoundingBalls, RoundingProducts |
| `inverse_factor` | 255-299 | contract | yes | proved here |  | ArithModel, JoinSec5B, KitFloat, LapRnd106Main, OutsideFactsV2, OutsideFactsV3, Rnd01Main, Rnd04Main, Rnd05Main, Rnd09Main, Rnd10Main, Rnd18Main, Rnd1bDefsA, Rnd20Main, Rnd21Main, Rnd25Main, Rnd2aA, Rnd2aDefsA, Rnd2bDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls, RoundingProducts |
| `batch_from_ball` | 311-327 | contract | yes | proved here |  | ArithModel, KitFloat, LapRnd121Float, LapRnd142V2NoBreakdown, OutsideFactsV2, OutsideFactsV3, Rnd01Main, Rnd04Main, Rnd09Main, Rnd141Aux, Rnd1bDefsA, Rnd205Main, Rnd2aDefsA, Rnd2bDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |
| `FrequencyForm.__init__` | 338-422 | contract | yes | proved here |  | ArithModel, CntNoBreakdown, JoinSec5B, KitFloat, LapRnd106Main, LapRnd118F, LapRnd119Main, LapRnd121Asm, LapRnd147Aux1, LapRnd147Aux3, OutsideFactsV2, OutsideFactsV3, OutsideFactsV4, OutsideFactsV5, Rnd01Main, Rnd03Main, Rnd04Main, Rnd05Main, Rnd09Main, Rnd101Main, Rnd10Main, Rnd111Main, Rnd112Main, Rnd140NoBreakdown, Rnd141Aux, Rnd18Main, Rnd19Main, Rnd1bDefsA, Rnd205Main, Rnd20Main, Rnd21Main, Rnd25Main, Rnd2aA, Rnd2aDefsA, Rnd2aDefsB, Rnd2bA, Rnd2bDefsA, Rnd39Aux1, Rnd39Aux3, Rnd4aDefsA, RoundingBalls, RoundingProducts |
| `FrequencyForm.block` | 435-489 | contract | yes | proved here |  | ArithModel, CntNoBreakdown, CrtFreeBridge, JoinSec5B, KitFloat, LapRnd106Main, LapRnd118C, LapRnd118I, LapRnd121Asm, LapRnd136Main, OutsideFactsV2, OutsideFactsV3, OutsideFactsV4, OutsideFactsV5, Rnd01Main, Rnd03Main, Rnd04Main, Rnd05Main, Rnd09Main, Rnd100Main, Rnd101Main, Rnd102Main, Rnd107Main, Rnd108Main, Rnd109Main, Rnd10Main, Rnd110Free, Rnd111Main, Rnd112Main, Rnd141Aux, Rnd141Free, Rnd18Main, Rnd19Main, Rnd1bDefsA, Rnd205Main, Rnd2aA, Rnd2aDefsA, Rnd2aDefsB, Rnd2bA, Rnd2bDefsA, Rnd39Aux1, Rnd39Aux3, Rnd4aDefsA, RoundingBalls, RoundingProducts |
| `FrequencyForm.blocks` | 491-554 | contract | yes | proved here |  | ArithModel, CntNoBreakdown, JoinSec5B, KitFloat, LapRnd106Main, LapRnd118A, LapRnd118B, LapRnd118C, LapRnd118D, LapRnd118E, LapRnd118F, LapRnd118G, LapRnd118H, LapRnd118I, LapRnd118J, LapRnd118Main, LapRnd119Form, LapRnd119Main, LapRnd121Asm, LapRnd121Float, LapRnd147Aux1, LapRnd147Aux3, OutsideFactsV2, OutsideFactsV3, OutsideFactsV4, OutsideFactsV5, Rnd01Main, Rnd03Main, Rnd04Main, Rnd05Main, Rnd09Main, Rnd100Main, Rnd101Main, Rnd102Main, Rnd103Main, Rnd107Main, Rnd108Main, Rnd109Main, Rnd10Main, Rnd111Main, Rnd112Main, Rnd113Main, Rnd115Main, Rnd116Main, Rnd117Main, Rnd140NoBreakdown, Rnd141Aux, Rnd18Main, Rnd19Main, Rnd1bDefsA, Rnd205Main, Rnd20Main, Rnd21Main, Rnd25Main, Rnd2aA, Rnd2aB, Rnd2aDefsA, Rnd2aDefsB, Rnd2aDefsB2, Rnd2aDefsC, Rnd2bA, Rnd2bDefsA, Rnd39Aux1, Rnd39Aux3, Rnd4aDefsA, RoundingBalls, RoundingProducts |

## cells/field_products.py

| function | lines | kind | Lean theorem | state | points not in Lean, on the page | supporting files |
|---|---|---|---|---|---|---|
| `triple_table` | 15-26 | exact |  | page with a proof by hand, no Lean |  |  |
| `FieldMultiplier.__init__` | 33-39 | exact |  | page only |  |  |
| `FieldMultiplier.__call__` | 48-61 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |
| `_lg_table` | 73-82 | exact |  | page only |  |  |

## cells/global_leaf.py

| function | lines | kind | Lean theorem | state | points not in Lean, on the page | supporting files |
|---|---|---|---|---|---|---|
| `split_below` | 30-38 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |

## cells/kernels/sampled_bound.cu

| function | lines | kind | Lean theorem | state | points not in Lean, on the page | supporting files |
|---|---|---|---|---|---|---|
| `hermitian_positive` | 23-43 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd01Main, Rnd03Main, Rnd1bDefsA, Rnd233Main, Rnd244Main, Rnd245Main, Rnd2aDefsA, Rnd3aC, Rnd3aDefsA, Rnd3aDefsB, Rnd4aDefsA, RoundingBalls |
| `sampled_extremes` | 66-183 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd01Main, Rnd03Main, Rnd1bDefsA, Rnd233Main, Rnd244Main, Rnd245Main, Rnd2aDefsA, Rnd39Aux1, Rnd3aC, Rnd3aDefsA, Rnd3aDefsB, Rnd4aDefsA, RoundingBalls |

## cells/leaf_data.py

| function | lines | kind | Lean theorem | state | points not in Lean, on the page | supporting files |
|---|---|---|---|---|---|---|
| `CellBlock.__init__` | 73-107 | exact |  | page with a proof by hand, no Lean |  |  |
| `CellBlock.yg` | 137-145 | contract | yes | proved here |  | ArithModel, KitFloat, LapRnd219Aux1, LapRnd219Aux2, LapRnd219Main, OutsideFactsV2, OutsideFactsV3, OutsideFactsV4, OutsideFactsV5, Rnd01Main, Rnd04Main, Rnd1bDefsA, Rnd201Main, Rnd221Main, Rnd2aDefsA, Rnd3aA, Rnd3aB, Rnd3aDefsA, Rnd4aDefsA, RoundingBalls |
| `CellBlock.yg_split` | 147-156 | contract | yes | proved here |  | ArithModel, KitFloat, LapRnd219Aux1, LapRnd219Aux2, LapRnd219Main, OutsideFactsV2, OutsideFactsV3, OutsideFactsV4, OutsideFactsV5, Rnd01Main, Rnd04Main, Rnd1bDefsA, Rnd201Main, Rnd221Main, Rnd2aDefsA, Rnd3aA, Rnd3aB, Rnd3aDefsA, Rnd4aDefsA, RoundingBalls |
| `CellBlock.split_bounds_sums` | 158-178 | exact |  | page only |  |  |
| `CellBlock._groups` | 188-217 | exact |  | page with a proof by hand, no Lean |  |  |
| `CellBlock.lower` | 299-310 | exact |  | page with a proof by hand, no Lean |  |  |
| `CellBlock._mode` | 348-387 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, LapRnd219Aux1, LapRnd219Aux2, OutsideFactsV2, OutsideFactsV3, OutsideFactsV4, OutsideFactsV5, Rnd01Main, Rnd04Main, Rnd1bDefsA, Rnd201Main, Rnd2aDefsA, Rnd3aA, Rnd3aDefsA, Rnd4aDefsA, RoundingBalls |
| `CellBlock.share_summary` | 417-444 | exact |  | page only |  |  |

## cells/leaf_setup.py

| function | lines | kind | Lean theorem | state | points not in Lean, on the page | supporting files |
|---|---|---|---|---|---|---|
| `shade_down` | 29-31 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `remainder_charges` | 156-163 | exact |  | page only |  |  |
| `BlockRules.__init__` | 169-184 | exact |  | page only |  |  |
| `BlockRules.weights` | 211-236 | exact |  | page with a proof by hand, no Lean |  |  |

## cells/mesh.py

| function | lines | kind | Lean theorem | state | points not in Lean, on the page | supporting files |
|---|---|---|---|---|---|---|
| `Quadtree.box` | 73-77 | exact |  | page only |  |  |
| `Quadtree.box_units` | 79-83 | exact |  | page only |  |  |

## cells/mode_weights.py

| function | lines | kind | Lean theorem | state | points not in Lean, on the page | supporting files |
|---|---|---|---|---|---|---|
| `ModeWeights.on_run` | 48-50 | exact |  | page only |  |  |

## cells/skeleton_maps.py

| function | lines | kind | Lean theorem | state | points not in Lean, on the page | supporting files |
|---|---|---|---|---|---|---|
| `_half_side_table` | 27-50 | exact |  | page only |  |  |
| `GaugedNumbering._cell_map` | 95-164 | exact | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `GaugedNumbering._flux` | 166-189 | exact |  | page only |  |  |

## cells/suprema.py

| function | lines | kind | Lean theorem | state | points not in Lean, on the page | supporting files |
|---|---|---|---|---|---|---|
| `legendre_at_chebyshev_zeros` | 53-70 | exact |  | page only |  |  |
| `roots_of_unity` | 73-81 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `sampled_bound` | 108-159 | contract | yes | proved here |  | ArithModel, KitFloat, OutsideFactsV2, OutsideFactsV3, Rnd01Main, Rnd03Main, Rnd1bDefsA, Rnd233Main, Rnd244Main, Rnd245Main, Rnd2aDefsA, Rnd39Aux1, Rnd3aC, Rnd3aDefsA, Rnd3aDefsB, Rnd4aDefsA, RoundingBalls |
| `CellSuprema.__init__` | 165-210 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, OutsideFactsV2, OutsideFactsV3, OutsideFactsV4, OutsideFactsV5, Rnd01Main, Rnd04Main, Rnd05Main, Rnd10Main, Rnd1bDefsA, Rnd201Main, Rnd2aDefsA, Rnd39Aux1, Rnd3aA, Rnd3aDefsA, Rnd4aDefsA, RoundingBalls |
| `CellSuprema.values_at_nodes` | 216-227 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |
| `CellSuprema.sup` | 229-254 | contract | yes | proved here |  | ArithModel, KitFloat, OutsideFactsV2, OutsideFactsV3, OutsideFactsV4, OutsideFactsV5, Rnd01Main, Rnd03Main, Rnd1bDefsA, Rnd201Main, Rnd233Main, Rnd244Main, Rnd245Main, Rnd2aDefsA, Rnd39Aux1, Rnd3aA, Rnd3aC, Rnd3aDefsA, Rnd3aDefsB, Rnd4aDefsA, RoundingBalls, Sampling, SamplingS0, SamplingS0Alternate, SamplingS0Compare, SamplingS0Zeros, SamplingS1Cos, SupSampling |
| `CellSuprema.sup_complex` | 256-269 | contract | yes | proved here |  | ArithModel, KitFloat, OutsideFactsV2, OutsideFactsV3, OutsideFactsV4, OutsideFactsV5, Rnd01Main, Rnd03Main, Rnd1bDefsA, Rnd201Main, Rnd233Main, Rnd244Main, Rnd245Main, Rnd2aDefsA, Rnd39Aux1, Rnd3aA, Rnd3aC, Rnd3aDefsA, Rnd3aDefsB, Rnd4aDefsA, RoundingBalls, Sampling, SamplingS0, SamplingS0Alternate, SamplingS0Compare, SamplingS0Zeros, SamplingS1Cos, SupSampling |

## cells/suprema_stage.py

| function | lines | kind | Lean theorem | state | points not in Lean, on the page | supporting files |
|---|---|---|---|---|---|---|
| `charges_table` | 59-90 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, LapRnd219Aux1, LapRnd219Aux2, OutsideFactsV2, OutsideFactsV3, OutsideFactsV4, OutsideFactsV5, Rnd01Main, Rnd04Main, Rnd1bDefsA, Rnd201Main, Rnd2aDefsA, Rnd3aA, Rnd3aB, Rnd3aDefsA, Rnd4aDefsA, RoundingBalls |

## checks/clauses.py

| function | lines | kind | Lean theorem | state | points not in Lean, on the page | supporting files |
|---|---|---|---|---|---|---|
| `dyadic` | 36-39 | exact |  | page only |  |  |
| `up` | 42-44 | exact |  | page only |  |  |
| `double_above` | 55-62 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |
| `at_most` | 77-79 | exact |  | page only |  |  |
| `agmon_factor` | 110-112 | exact |  | page only |  |  |
| `coercive_l2_side` | 115-117 | exact |  | page only |  |  |
| `adjoint_defects` | 131-158 | exact |  | page with a proof by hand, no Lean |  |  |
| `inclusions` | 161-169 | exact |  | page only |  |  |
| `certificate` | 183-403 | exact | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `weights_run` | 411-435 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `table_gaps` | 438-474 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |
| `first_radial_row` | 517-572 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd205Main, Rnd2aDefsA, Rnd3aDefsA, Rnd433Main, Rnd4aDefsA, Rnd5aC, Rnd5aDefsA, Rnd5aDefsB, RoundingBalls |
| `upper_double` | 582-584 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |
| `beyond_square` | 587-596 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |
| `field_format_faults` | 691-736 | exact |  | page only |  |  |
| `hold_faults` | 739-760 | exact |  | page only |  |  |
| `side_conditions` | 763-948 | exact |  | page with a proof by hand, no Lean |  |  |

## checks/data_conditions.py

| function | lines | kind | Lean theorem | state | points not in Lean, on the page | supporting files |
|---|---|---|---|---|---|---|
| `holds_sqrt_above` | 56-62 | exact |  | page only |  |  |
| `holds_allowance_verdict` | 218-280 | exact |  | page with a proof by hand, no Lean |  |  |
| `holds_column_verdict` | 302-341 | exact |  | page with a proof by hand, no Lean |  |  |
| `check_splineLevels` | 377-382 | exact |  | page only |  |  |
| `holds_piece_verdict` | 433-481 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `_pair` | 542-556 | exact |  | page only |  |  |
| `check_couplings_normal` | 624-625 | exact |  | page only |  |  |
| `check_a_omega_le` | 646-647 | exact |  | page only |  |  |
| `check_projected_conditions` | 735-737 | exact |  | page with a proof by hand, no Lean |  |  |
| `_exponent_sum` | 801-804 | exact |  | page only |  |  |
| `check_exponent_sums` | 819-821 | exact |  | page only |  |  |
| `_prefactor_test` | 830-868 | exact |  | page with a proof by hand, no Lean |  |  |
| `finite_log2_bounds` | 1523-1543 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `finite_tau_faults` | 1604-1628 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `check_paperScalars_within` | 1677-1680 | exact |  | page only |  |  |
| `check_weightDegrees_le` | 1715-1717 | exact |  | page only |  |  |
| `check_pressureOrders` | 1738-1740 | exact |  | page only |  |  |
| `check_modelDegrees` | 1790-1792 | exact |  | page only |  |  |
| `spans_verdict` | 1868-1897 | exact |  | page only |  |  |

## checks/free_count.py

| function | lines | kind | Lean theorem | state | points not in Lean, on the page | supporting files |
|---|---|---|---|---|---|---|
| `count_free` | 42-90 | exact |  | page with a proof by hand, no Lean |  |  |

## checks/fronts_exact.py

| function | lines | kind | Lean theorem | state | points not in Lean, on the page | supporting files |
|---|---|---|---|---|---|---|
| `dyadic` | 31-41 | exact |  | page only |  |  |
| `check_front` | 89-195 | exact |  | page with a proof by hand, no Lean |  |  |

## checks/mode_rule.py

| function | lines | kind | Lean theorem | state | points not in Lean, on the page | supporting files |
|---|---|---|---|---|---|---|
| `mode_rule_tests` | 35-75 | exact |  | page with a proof by hand, no Lean |  |  |

## checks/side_conditions.py

| function | lines | kind | Lean theorem | state | points not in Lean, on the page | supporting files |
|---|---|---|---|---|---|---|
| `disc_tables` | 143-152 | exact |  | page only |  |  |
| `second_model_frame` | 278-291 | exact |  | page only |  |  |
| `m2_exact` | 349-375 | exact | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `skeleton_degree` | 458-464 | exact |  | page only |  |  |
| `side_conditions` | 580-692 | exact |  | page with a proof by hand, no Lean |  |  |

## checks/underflow.py

| function | lines | kind | Lean theorem | state | points not in Lean, on the page | supporting files |
|---|---|---|---|---|---|---|
| `_note` | 40-49 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `_lowered` | 100-101 | part, with a section |  | page with a proof by hand, no Lean |  |  |
| `checked_single.single` | 176-180 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |

## count/conformity_fields.py

| function | lines | kind | Lean theorem | state | points not in Lean, on the page | supporting files |
|---|---|---|---|---|---|---|
| `TraceFields.data` | 70-74 | exact |  | page with a proof by hand, no Lean |  |  |

## count/conformity_gauge.py

| function | lines | kind | Lean theorem | state | points not in Lean, on the page | supporting files |
|---|---|---|---|---|---|---|
| `legendre` | 41-43 | exact |  | page only |  |  |
| `pi_on_z_side` | 74-77 | exact |  | page only |  |  |
| `kernel_identity` | 80-93 | exact |  | page with a proof by hand, no Lean |  |  |
| `check_gauge` | 145-309 | exact |  | page with a proof by hand, no Lean |  |  |
| `_trace_maps` | 312-371 | part, with a section |  | page with a proof by hand, no Lean |  |  |

## count/conformity_maps.py

| function | lines | kind | Lean theorem | state | points not in Lean, on the page | supporting files |
|---|---|---|---|---|---|---|
| `zero_on_plane` | 52-58 | part, with a section |  | page only |  |  |
| `selection_holds` | 61-74 | exact |  | page with a proof by hand, no Lean |  |  |
| `ball_map_holds` | 77-102 | exact |  | page with a proof by hand, no Lean |  |  |

## count/count.py

| function | lines | kind | Lean theorem | state | points not in Lean, on the page | supporting files |
|---|---|---|---|---|---|---|
| `check_constants` | 70-90 | exact |  | page only |  |  |
| `check_block_runs` | 98-118 | exact |  | page only |  |  |
| `omega1_interval` | 121-133 | exact |  | page with a proof by hand, no Lean |  |  |
| `tau_rows_in_envelope` | 136-143 | exact |  | page only |  |  |
| `cell_radii` | 146-149 | exact |  | page only |  |  |
| `check_global_leaf` | 152-184 | exact |  | page with a proof by hand, no Lean |  |  |
| `check_exterior` | 187-205 | exact |  | page only |  |  |
| `check_plane_patches` | 208-220 | exact |  | page only |  |  |

## data/format.py

| function | lines | kind | Lean theorem | state | points not in Lean, on the page | supporting files |
|---|---|---|---|---|---|---|
| `_support_end` | 52-61 | part, with a section |  | page with a proof by hand, no Lean |  |  |
| `_origin_conventions` | 64-90 | part, with a section |  | page with a proof by hand, no Lean |  |  |
| `check_field` | 93-134 | exact |  | page with a proof by hand, no Lean |  |  |
| `combine` | 146-193 | exact |  | page with a proof by hand, no Lean |  |  |

## data/read.py

| function | lines | kind | Lean theorem | state | points not in Lean, on the page | supporting files |
|---|---|---|---|---|---|---|
| `degree` | 139-140 | exact |  | page only |  |  |
| `_x_half` | 160-173 | exact |  | page only |  |  |
| `_entities` | 250-265 | exact |  | page with a proof by hand, no Lean |  |  |
| `_Family.close` | 284-340 | exact |  | page with a proof by hand, no Lean |  |  |
| `_alternating` | 358-360 | exact |  | page only |  |  |
| `_parity` | 363-365 | exact |  | page only |  |  |
| `_half_families` | 368-441 | exact |  | page with a proof by hand, no Lean |  |  |
| `flip_map` | 444-461 | exact |  | page only |  |  |
| `full_domain` | 469-537 | exact |  | page with a proof by hand, no Lean |  |  |
| `vanishing_order_at_origin` | 540-548 | exact |  | page only |  |  |
| `check_cutoff` | 563-574 | exact |  | page only |  |  |
| `potentials` | 587-683 | exact |  | page with a proof by hand, no Lean |  |  |
| `Data.orbit_parameters` | 766-781 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `Data.certificate_cells` | 838-847 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `Data.port` | 1054-1078 | exact |  | page with a proof by hand, no Lean |  |  |
| `Data._parameters` | 1128-1183 | exact |  | page with a proof by hand, no Lean |  |  |

## defect/defect.py

| function | lines | kind | Lean theorem | state | points not in Lean, on the page | supporting files |
|---|---|---|---|---|---|---|
| `_upper` | 52-54 | exact |  | page only |  |  |
| `upper_decimal` | 57-62 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `midpoint_and_radius` | 65-68 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `_root_sum_of_squares` | 71-74 | exact |  | page only |  |  |
| `_quadratic_factory` | 93-110 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `defect_bounds` | 113-175 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `norms_bounds` | 178-276 | contract | yes | proved here |  | ArithModel, KitFloat, OutsideFactsV2, OutsideFactsV3, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `_sweep_part` | 387-486 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `merge` | 511-541 | exact |  | page with a proof by hand, no Lean |  |  |

## defect/projected.py

| function | lines | kind | Lean theorem | state | points not in Lean, on the page | supporting files |
|---|---|---|---|---|---|---|
| `twice_off_mean` | 36-38 | exact |  | page only |  |  |
| `legendre` | 41-46 | contract | yes | proved here |  | ArithModel, KitFloat, OutsideFactsV2, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, Rnd4aDefsC, RoundingBalls, RoundingProducts |
| `gauss_on_card` | 52-60 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `ring_pieces` | 76-131 | contract | yes | proved here except for points not in Lean | 1 marked as not in Lean | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `cell_pieces` | 134-147 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `centre_half` | 152-153 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `log_majorant` | 174-225 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, OutsideFactsV2, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls, RoundingProducts |
| `piece_rules` | 228-271 | contract | yes | proved here |  | ArithModel, ArithWitnessMain, ChebyshevSeries, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls, Sup46aMain |
| `centre_harmonics` | 276-349 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd01Main, Rnd03Main, Rnd04Main, Rnd05Main, Rnd09Main, Rnd10Main, Rnd18Main, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd39Aux3, Rnd4aDefsA, RoundingBalls, RoundingProducts |
| `rounding_per_bound` | 376-405 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `fit_residual` | 438-445 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, Rnd4aDefsC, RoundingBalls |
| `projected_defect` | 452-678 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `piece_moments` | 685-748 | contract | yes | proved here |  | ArithModel, KitFloat, OutsideFactsV2, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, Rnd4aDefsC, RoundingBalls, RoundingProducts |
| `norm_bound_holds` | 755-774 | exact |  | page with a proof by hand, no Lean |  |  |
| `defect_bound_holds` | 777-796 | exact |  | page with a proof by hand, no Lean |  |  |
| `gram_factors` | 799-814 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `projected_bound` | 817-891 | contract | yes | proved here except for points not in Lean | 1 marked as not in Lean | ArithModel, KitFloat, OutsideFactsV2, OutsideFactsV3, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |

## defect/projected_stage.py

| function | lines | kind | Lean theorem | state | points not in Lean, on the page | supporting files |
|---|---|---|---|---|---|---|
| `_cells` | 25-45 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `_merge` | 104-121 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |

## defect/ranges.py

| function | lines | kind | Lean theorem | state | points not in Lean, on the page | supporting files |
|---|---|---|---|---|---|---|
| `smallest_accumulated_radius` | 96-106 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |
| `check_tangent_suprema` | 109-111 | exact |  | page only |  |  |
| `check_magnitudes` | 151-158 | exact |  | page only |  |  |
| `check_rule_parameters` | 161-172 | exact |  | page only |  |  |
| `factor_sizes` | 202-230 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd01Main, Rnd04Main, Rnd05Main, Rnd10Main, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |
| `check_adjoint_parameters` | 250-260 | exact |  | page only |  |  |

## elimination/block.py

| function | lines | kind | Lean theorem | state | points not in Lean, on the page | supporting files |
|---|---|---|---|---|---|---|
| `full_from_lower` | 42-73 | exact |  | page only |  |  |

## elimination/factor.py

| function | lines | kind | Lean theorem | state | points not in Lean, on the page | supporting files |
|---|---|---|---|---|---|---|
| `TileElimination.negate_columns` | 155-163 | exact |  | page only |  |  |
| `TileElimination.residues_of` | 165-175 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `_Sweep.update` | 214-233 | contract | yes | proved here |  | ArithModel, KitFloat, LapRnd121Sums, Rnd1bDefsA, Rnd2aDefsA, Rnd2aDefsB, Rnd4aDefsA, RoundingBalls |
| `_Sweep.diagonal` | 235-270 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `_Sweep.panel` | 272-295 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, LapRnd121Sums, Rnd1bDefsA, Rnd2aDefsA, Rnd2aDefsB, Rnd4aDefsA, RoundingBalls |
| `_Sweep.recurse` | 297-311 | contract | yes | proved here |  | ArithModel, KitFloat, LapRnd121Sums, Rnd1bDefsA, Rnd2aDefsA, Rnd2aDefsB, Rnd4aDefsA, RoundingBalls |
| `pending_surplus` | 560-566 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |
| `PackedFront.diag_shift` | 723-735 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd01Main, Rnd04Main, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `PackedFront.pivot_tiles` | 761-848 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, LapRnd121Rows, LapRnd121Sums, Rnd01Main, Rnd04Main, Rnd1bDefsA, Rnd2aDefsA, Rnd2aDefsB, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |
| `PackedFront.rows_of_x` | 893-969 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, LapRnd121Rows, LapRnd121Sums, Rnd1bDefsA, Rnd2aA, Rnd2aDefsA, Rnd2aDefsB, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |
| `PackedFront.schur_complement` | 971-1104 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, Rnd01Main, Rnd04Main, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |
| `PackedFront.conclude` | 1130-1175 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |
| `eliminate_front_dense` | 1178-1301 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, LapRnd121Rows, LapRnd121Sums, OutsideFactsV2, OutsideFactsV3, Rnd1bDefsA, Rnd2aDefsA, Rnd2aDefsB, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |
| `_dense_schur` | 1304-1327 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, LapRnd121Sums, Rnd1bDefsA, Rnd2aDefsA, Rnd2aDefsB, Rnd4aDefsA, RoundingBalls |

## elimination/kernels/factor.cu

| function | lines | kind | Lean theorem | state | points not in Lean, on the page | supporting files |
|---|---|---|---|---|---|---|
| `to_words` | 22-27 | exact |  | page only |  |  |
| `zero_words` | 29-33 | exact |  | page only |  |  |
| `negate_words` | 38-44 | exact |  | page only |  |  |
| `words_to_pair` | 63-68 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd01Main, Rnd04Main, Rnd132Main, Rnd1bDefsA, Rnd2aDefsA, Rnd2bA, Rnd2bDefsA, Rnd4aDefsA, RoundingBalls |
| `extend_add` | 71-79 | contract | yes | proved here |  | ArithModel, KitFloat, LapRnd147Aux1, LapRnd170Main, Rnd01Main, Rnd04Main, Rnd1bDefsA, Rnd2aDefsA, Rnd2bC, Rnd2bDefsB, Rnd4aDefsA, RoundingBalls |
| `raise_max` | 103-103 | exact |  | page only |  |  |
| `pack_rows` | 111-149 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |
| `unpack_rows` | 185-239 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, LapRnd147Aux1, LapRnd170Main, Rnd01Main, Rnd04Main, Rnd132Main, Rnd1bDefsA, Rnd2aDefsA, Rnd2bA, Rnd2bC, Rnd2bDefsA, Rnd2bDefsB, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |
| `packed_residues` | 245-275 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `reconstruct` | 281-310 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, Rnd01Main, Rnd04Main, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |
| `add_lower` | 333-372 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, LapRnd147Aux1, LapRnd170Main, Rnd01Main, Rnd04Main, Rnd1bDefsA, Rnd2aDefsA, Rnd2bC, Rnd2bDefsB, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |
| `renumber_entries` | 379-416 | exact |  | page with a proof by hand, no Lean |  |  |
| `pack_piece` | 424-468 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |

## elimination/numeric.py

| function | lines | kind | Lean theorem | state | points not in Lean, on the page | supporting files |
|---|---|---|---|---|---|---|
| `eliminate_fronts` | 103-378 | contract | yes | one step in Lean, rest by hand; points not in Lean | 1 marked as not in Lean | ArithModel, KitFloat, LapRnd121Rows, LapRnd121Sums, LapRnd147Aux1, LapRnd170Main, OutsideFactsV2, OutsideFactsV3, Rnd01Main, Rnd04Main, Rnd1bDefsA, Rnd2aDefsA, Rnd2aDefsB, Rnd2bC, Rnd2bDefsB, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |
| `eliminate_fronts.assemble` | 197-250 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, LapRnd121Sums, LapRnd147Aux1, LapRnd170Main, Rnd01Main, Rnd04Main, Rnd1bDefsA, Rnd2aDefsA, Rnd2bC, Rnd2bDefsB, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |

## elimination/stored_forms.py

| function | lines | kind | Lean theorem | state | points not in Lean, on the page | supporting files |
|---|---|---|---|---|---|---|
| `Ranks.reduce_sum` | 119-122 | exact |  | page with a proof by hand, no Lean |  |  |
| `_residue_tile` | 306-339 | contract | yes | one step in Lean, rest by hand |  | LapRnd106Main, Rnd2aDefsA |
| `ResidueSum.accumulate` | 358-372 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, LapRnd106Main, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `_pack_form` | 447-524 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |
| `form_from_pieces` | 709-860 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, OutsideFactsV2, OutsideFactsV3, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |

## exterior/labels.py

| function | lines | kind | Lean theorem | state | points not in Lean, on the page | supporting files |
|---|---|---|---|---|---|---|
| `lowered` | 27-29 | contract | yes | proved here |  | ArithModel, KitFloat, OutsideFactsV2, OutsideFactsV3, OutsideFactsV5, Rnd01Main, Rnd1bDefsA, Rnd200Main, Rnd205Main, Rnd2aDefsA, Rnd3aA, Rnd3aDefsA, Rnd400V2Main, Rnd402Main, Rnd403Main, Rnd4aDefsA, Rnd5aA, Rnd5aDefsA, Rnd5aV2, RoundingBalls |
| `pointwise_test` | 32-44 | contract | yes | proved here |  | ArithModel, KitFloat, OutsideFactsV2, OutsideFactsV3, OutsideFactsV5, Rnd01Main, Rnd1bDefsA, Rnd200Main, Rnd205Main, Rnd2aDefsA, Rnd39Aux1, Rnd3aA, Rnd3aDefsA, Rnd400V2Main, Rnd402Main, Rnd403Main, Rnd4aDefsA, Rnd5aA, Rnd5aDefsA, Rnd5aV2, RoundingBalls |
| `exterior_labels` | 59-286 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, OutsideFactsV2, OutsideFactsV3, OutsideFactsV5, Rnd01Main, Rnd1bDefsA, Rnd200Main, Rnd205Main, Rnd2aDefsA, Rnd39Aux1, Rnd3aA, Rnd3aDefsA, Rnd400V2Main, Rnd402Main, Rnd403Main, Rnd419Main, Rnd4aDefsA, Rnd5aA, Rnd5aB, Rnd5aDefsA, Rnd5aDefsB, Rnd5aV2, RoundingBalls |

## final.py

| function | lines | kind | Lean theorem | state | points not in Lean, on the page | supporting files |
|---|---|---|---|---|---|---|
| `ball` | 36-43 | exact |  | page only |  |  |
| `floored` | 46-50 | exact |  | page only |  |  |
| `square_up` | 66-68 | exact |  | page only |  |  |
| `root_up` | 71-73 | exact |  | page only |  |  |
| `upper_end` | 76-92 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `gather` | 165-180 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `check_consistency` | 200-271 | exact |  | page only |  |  |
| `over_box` | 464-469 | exact |  | page with a proof by hand, no Lean |  |  |
| `pin_charge` | 472-493 | exact | yes | proved here |  | ArithModel, KitFloat |
| `last_inequalities` | 496-673 | exact | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |

## holds/columns.py

| function | lines | kind | Lean theorem | state | points not in Lean, on the page | supporting files |
|---|---|---|---|---|---|---|
| `exact_columns` | 12-31 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, OutsideFactsV2, OutsideFactsV3, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `rounding_of_columns` | 58-79 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |

## holds/covers.py

| function | lines | kind | Lean theorem | state | points not in Lean, on the page | supporting files |
|---|---|---|---|---|---|---|
| `boundary_value` | 26-31 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd3aDefsA, Rnd4aDefsA, RoundingBalls |
| `_origin_pieces` | 55-67 | part, with a section |  | page with a proof by hand, no Lean |  |  |
| `pieces` | 70-125 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |
| `_cover_interval` | 128-162 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd3aDefsA, Rnd4aDefsA, RoundingBalls |
| `Disc.__init__` | 171-175 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `Disc.__add__` | 177-180 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `Disc.__sub__` | 182-185 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `Disc.__mul__` | 187-192 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `Disc.inv` | 194-198 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |
| `Disc.sqrt` | 200-207 | contract | yes | proved here |  | ArithModel, KitFloat, OutsideFactsV3, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |
| `Disc.cos_sin` | 209-211 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |
| `Disc.upper` | 213-215 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `Disc.ellipse` | 217-220 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |
| `param_map` | 230-271 | contract | yes | proved here |  | ArithModel, KitFloat, OutsideFactsV3, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |
| `ellipse_boundary` | 289-293 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, Rnd4cDefsA, RoundingBalls |
| `ellipse_fill` | 296-305 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `segment` | 308-310 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |

## holds/enclosures.py

| function | lines | kind | Lean theorem | state | points not in Lean, on the page | supporting files |
|---|---|---|---|---|---|---|
| `raised_moduli` | 42-49 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |
| `gauss_rule` | 61-71 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `reflection` | 74-82 | exact |  | page only |  |  |
| `Mesh.__init__` | 88-98 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `HoldErrors.__init__` | 239-284 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `HoldErrors.cell` | 286-342 | contract | yes | proved here |  | ArithModel, KitFloat, OutsideFactsV2, OutsideFactsV3, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls, RoundingProducts |
| `HoldErrors.form` | 344-433 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `HoldErrors._bounds` | 435-483 | contract | yes | proved here |  | ArithModel, KitFloat, OutsideFactsV3, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, Rnd4cDefsA, RoundingBalls |
| `HoldErrors._majorants` | 485-528 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |
| `HoldErrors.weights_of_pieces` | 530-554 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd3aDefsA, Rnd4aDefsA, RoundingBalls |
| `HoldErrors.cell_errors` | 556-643 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, OutsideFactsV2, OutsideFactsV3, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |
| `HoldErrors._quadrature` | 645-754 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, OutsideFactsV2, OutsideFactsV3, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd3aDefsA, Rnd4aDefsA, RoundingBalls |
| `family_part` | 757-786 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |

## holds/fields.py

| function | lines | kind | Lean theorem | state | points not in Lean, on the page | supporting files |
|---|---|---|---|---|---|---|
| `hermite_legendre_table` | 58-76 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `derivative_matrix` | 79-84 | exact |  | page only |  |  |
| `_legendre_values` | 87-95 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |

## holds/merge.py

| function | lines | kind | Lean theorem | state | points not in Lean, on the page | supporting files |
|---|---|---|---|---|---|---|
| `_exact` | 37-39 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd405Main, Rnd4aDefsA, Rnd5aA, Rnd5aDefsA, RoundingBalls |
| `positive_definite` | 68-77 | exact | yes | proved here |  | none |
| `merge_parts` | 80-157 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, OutsideFactsV2, OutsideFactsV3, Rnd1bDefsA, Rnd2aDefsA, Rnd405Main, Rnd4aDefsA, Rnd5aA, Rnd5aDefsA, RoundingBalls |

## holds/splines.py

| function | lines | kind | Lean theorem | state | points not in Lean, on the page | supporting files |
|---|---|---|---|---|---|---|
| `product` | 39-45 | exact |  | page only |  |  |
| `derivative` | 48-49 | exact |  | page only |  |  |
| `hermite_bubble_basis` | 76-91 | exact |  | page with a proof by hand, no Lean |  |  |
| `legendre_polynomials` | 94-100 | exact |  | page only |  |  |
| `in_legendre` | 103-111 | exact |  | page only |  |  |
| `HoldSplines.check_traces` | 273-296 | exact |  | page with a proof by hand, no Lean |  |  |
| `HoldSplines.check_structure` | 298-338 | exact |  | page with a proof by hand, no Lean |  |  |
| `HoldSplines.pieces` | 346-378 | part, with a section |  | page with a proof by hand, no Lean |  |  |
| `HoldSplines.columns` | 380-456 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, OutsideFactsV2, OutsideFactsV3, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |

## models/cell_models.py

| function | lines | kind | Lean theorem | state | points not in Lean, on the page | supporting files |
|---|---|---|---|---|---|---|
| `chebyshev_values` | 56-65 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd250Main, Rnd2aDefsA, Rnd3bA, Rnd3bDefsA, Rnd4aDefsA, RoundingBalls |
| `StatePolynomials.__init__` | 72-107 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |
| `StatePolynomials._prepare` | 124-196 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, OutsideFactsV2, OutsideFactsV3, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |
| `local_coordinates` | 199-206 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `amplitudes` | 209-242 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd01Main, Rnd1bDefsA, Rnd250Main, Rnd2aDefsA, Rnd39Aux1, Rnd3bA, Rnd3bDefsA, Rnd4aDefsA, RoundingBalls |
| `orthonormal_legendre` | 259-267 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd250Main, Rnd2aDefsA, Rnd39Aux1, Rnd3bA, Rnd3bDefsA, Rnd4aDefsA, RoundingBalls |
| `quantities` | 276-279 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `radial_phase` | 282-284 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `_frobenius_along` | 287-289 | contract | yes | proved here |  | ArithModel, KitFloat, OutsideFactsV2, OutsideFactsV3, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |
| `_primitive_bounds` | 372-444 | contract | yes | proved here |  | ArithModel, ChebyshevSeries, KitFloat, OutsideFactsV3, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |
| `majorants` | 455-516 | contract | yes | proved here |  | ArithModel, KitFloat, OutsideFactsV2, OutsideFactsV3, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls, RoundingProducts |
| `_truncation` | 546-558 | contract | yes | proved here |  | ArithModel, ChebyshevSeries, KitFloat, OutsideFactsV2, OutsideFactsV3, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls, Sup46aMain |
| `_model_values` | 566-575 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd250Main, Rnd2aDefsA, Rnd39Aux1, Rnd3bA, Rnd3bDefsA, Rnd4aDefsA, RoundingBalls |
| `_model_rounding` | 578-587 | contract | yes | proved here |  | ArithModel, KitFloat, OutsideFactsV2, OutsideFactsV3, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |
| `enclose` | 590-745 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, OutsideFactsV2, OutsideFactsV3, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |

## models/exact_checks.py

| function | lines | kind | Lean theorem | state | points not in Lean, on the page | supporting files |
|---|---|---|---|---|---|---|
| `semi_axes` | 56-59 | exact |  | page only |  |  |
| `radius_lower_bound` | 62-71 | exact |  | page with a proof by hand, no Lean |  |  |
| `CornerMargin.inside` | 80-87 | exact |  | page only |  |  |
| `check_filling` | 96-128 | exact |  | page with a proof by hand, no Lean |  |  |
| `check_segment` | 131-142 | exact |  | page only |  |  |
| `check_boundary` | 145-163 | exact |  | page with a proof by hand, no Lean |  |  |
| `check_full` | 166-175 | exact |  | page only |  |  |
| `check_geometry` | 210-244 | exact |  | page with a proof by hand, no Lean |  |  |

## models/stage.py

| function | lines | kind | Lean theorem | state | points not in Lean, on the page | supporting files |
|---|---|---|---|---|---|---|
| `_hold_checks` | 152-178 | exact |  | page with a proof by hand, no Lean |  |  |

## orbit/bases.py

| function | lines | kind | Lean theorem | state | points not in Lean, on the page | supporting files |
|---|---|---|---|---|---|---|
| `degree_of` | 46-48 | exact |  | page only |  |  |
| `normaliser` | 132-141 | exact |  | page only |  |  |
| `hermite_exact` | 165-177 | exact |  | page with a proof by hand, no Lean |  |  |
| `hermite_values` | 195-211 | exact |  | page with a proof by hand, no Lean |  |  |
| `constant_values` | 214-216 | exact |  | page only |  |  |

## orbit/box.py

| function | lines | kind | Lean theorem | state | points not in Lean, on the page | supporting files |
|---|---|---|---|---|---|---|
| `weighted_square` | 138-144 | exact |  | page only |  |  |
| `tangent_program` | 147-191 | exact |  | page with a proof by hand, no Lean |  |  |
| `square_degree` | 207-209 | exact |  | page only |  |  |
| `tested_degree` | 212-215 | exact |  | page only |  |  |
| `widen_torus` | 218-220 | exact |  | page with a proof by hand, no Lean |  |  |
| `plan_tangent` | 234-274 | exact |  | page with a proof by hand, no Lean |  |  |
| `parseval_program` | 285-290 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, OutsideFactsV2, Rnd01Main, Rnd03Main, Rnd04Main, Rnd05Main, Rnd09Main, Rnd10Main, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd39Aux3, Rnd4aDefsA, RoundingBalls, RoundingProducts |
| `row_square` | 293-296 | contract | yes | proved here |  | ArithModel, KitFloat, OutsideFactsV2, OutsideFactsV3, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |
| `upper_end` | 302-305 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls, RoundingProducts |
| `cell_tangent` | 319-490 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, OutsideFactsV2, OutsideFactsV3, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls, RoundingProducts |
| `test_field_analysis` | 493-516 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, OutsideFactsV2, OutsideFactsV3, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls, RoundingProducts |
| `analyse_samples` | 519-527 | contract | yes | proved here |  | ArithModel, KitFloat, OutsideFactsV2, OutsideFactsV3, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |
| `pair_with_tests` | 530-537 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, OutsideFactsV2, OutsideFactsV3, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `add_pairing` | 540-557 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls, RoundingProducts |
| `quadratic_program` | 560-613 | exact |  | page only |  |  |
| `cross_program` | 617-627 | exact |  | page only |  |  |
| `plan_quadratic` | 630-676 | exact |  | page only |  |  |
| `cell_quadratic` | 679-805 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, OutsideFactsV2, OutsideFactsV3, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls, RoundingProducts |
| `plan_linear` | 808-830 | exact |  | page only |  |  |
| `cell_linear` | 833-871 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, OutsideFactsV2, OutsideFactsV3, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |
| `plan_centre` | 961-1017 | exact |  | page only |  |  |
| `cell_centre` | 1020-1079 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, OutsideFactsV2, Rnd01Main, Rnd03Main, Rnd04Main, Rnd05Main, Rnd09Main, Rnd10Main, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd39Aux3, Rnd4aDefsA, RoundingBalls, RoundingProducts |
| `plan_norms` | 1104-1110 | exact |  | page only |  |  |
| `plan_curl` | 1123-1131 | exact |  | page only |  |  |
| `join_parts` | 1148-1183 | exact |  | page with a proof by hand, no Lean |  |  |
| `zone_norm` | 1194-1203 | exact |  | page with a proof by hand, no Lean |  |  |

## orbit/cell_grid.py

| function | lines | kind | Lean theorem | state | points not in Lean, on the page | supporting files |
|---|---|---|---|---|---|---|
| `radial_node_values` | 45-69 | exact |  | page with a proof by hand, no Lean |  |  |
| `CellGrid.__init__` | 82-131 | exact |  | page with a proof by hand, no Lean |  |  |
| `CellGrid.table` | 173-206 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, LapRnd32Main, OutsideFactsV5, Rnd01Main, Rnd03Main, Rnd18Main, Rnd1bA, Rnd1bDefsA, Rnd2aDefsA, Rnd31Main, Rnd39Aux1, Rnd4aDefsA, RoundingBalls, RoundingProducts |
| `CellGrid.weight_rule` | 256-278 | exact |  | page with a proof by hand, no Lean |  |  |
| `CellGrid.weights` | 280-300 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, Rnd01Main, Rnd04Main, Rnd05Main, Rnd10Main, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls, RoundingProducts |

## orbit/defect_program.py

| function | lines | kind | Lean theorem | state | points not in Lean, on the page | supporting files |
|---|---|---|---|---|---|---|
| `DefectFormulas.__init__` | 73-100 | exact |  | page only |  |  |
| `DefectFormulas.jets` | 102-126 | exact |  | page only |  |  |
| `DefectFormulas.dx_q` | 128-132 | exact |  | page only |  |  |
| `DefectFormulas.spherical` | 134-154 | exact |  | page only |  |  |
| `DefectFormulas.slots` | 156-215 | exact |  | page with a proof by hand, no Lean |  |  |
| `evaluate_batch` | 358-406 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |

## orbit/polynomials.py

| function | lines | kind | Lean theorem | state | points not in Lean, on the page | supporting files |
|---|---|---|---|---|---|---|
| `BoxPolynomial.__add__` | 57-63 | exact |  | page only |  |  |
| `BoxPolynomial.__sub__` | 70-71 | exact |  | page only |  |  |
| `BoxPolynomial.__rsub__` | 73-74 | exact |  | page only |  |  |
| `BoxPolynomial.__mul__` | 76-83 | exact |  | page only |  |  |
| `join_degrees` | 88-103 | exact |  | page with a proof by hand, no Lean |  |  |
| `count_degree` | 109-137 | exact |  | page with a proof by hand, no Lean |  |  |
| `spline_pieces` | 145-174 | exact |  | page only |  |  |
| `inner_knot_multiplicity` | 177-181 | exact |  | page only |  |  |

## orbit/suprema.py

| function | lines | kind | Lean theorem | state | points not in Lean, on the page | supporting files |
|---|---|---|---|---|---|---|
| `covering_radius` | 38-46 | exact |  | page only |  |  |
| `plan_suprema` | 49-65 | exact |  | page with a proof by hand, no Lean |  |  |
| `cell_suprema` | 68-125 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls, RoundingProducts |
| `lp_program` | 129-147 | exact |  | page only |  |  |
| `plan_lp` | 150-165 | exact |  | page only |  |  |
| `cell_lp` | 168-240 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, OutsideFactsV2, OutsideFactsV3, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls, RoundingProducts |
| `l3_bounds` | 243-255 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |

## orbit/tables.py

| function | lines | kind | Lean theorem | state | points not in Lean, on the page | supporting files |
|---|---|---|---|---|---|---|
| `arb_to_ball` | 66-72 | contract | yes | proved here |  | ArithModel, KitFloat, LapRnd32Main, OutsideFactsV5, Rnd01Main, Rnd18Main, Rnd1bA, Rnd1bDefsA, Rnd2aDefsA, Rnd31Main, Rnd39Aux1, Rnd4aDefsA, RoundingBalls, RoundingProducts |
| `gauss_legendre_01` | 75-82 | exact |  | page only |  |  |
| `gauss_nodes` | 85-91 | exact |  | page only |  |  |
| `basis_table_on_cell` | 163-180 | exact |  | page with a proof by hand, no Lean |  |  |
| `chebyshev_majorant` | 183-210 | exact |  | page with a proof by hand, no Lean |  |  |
| `radial_weights_on_cell` | 213-284 | contract | yes | proved here |  | ArithModel, ChebyshevSeries, Est17Main, Est18Main, KitFloat, LapRnd32Main, OutsideFactsV5, Rnd01Main, Rnd18Main, Rnd1bA, Rnd1bDefsA, Rnd2aDefsA, Rnd31Main, Rnd39Aux1, Rnd4aDefsA, RoundingBalls, RoundingProducts, Sup46aMain, Sup46cMain, Sup47Main |
| `angular_weights_on_cell` | 287-318 | contract | yes | proved here |  | ArithModel, ChebyshevSeries, Est17Main, Est18Main, KitFloat, LapRnd32Main, OutsideFactsV5, Rnd01Main, Rnd18Main, Rnd1bA, Rnd1bDefsA, Rnd2aDefsA, Rnd31Main, Rnd39Aux1, Rnd4aDefsA, RoundingBalls, RoundingProducts, Sup46aMain, Sup46cMain, Sup47Main |

## orbit/torus.py

| function | lines | kind | Lean theorem | state | points not in Lean, on the page | supporting files |
|---|---|---|---|---|---|---|
| `roots_of_unity` | 28-35 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, LapRnd32Main, OutsideFactsV5, Rnd01Main, Rnd18Main, Rnd1bA, Rnd1bDefsA, Rnd2aDefsA, Rnd31Main, Rnd39Aux1, Rnd4aDefsA, RoundingBalls, RoundingProducts |
| `small_program` | 43-48 | exact |  | page only |  |  |
| `torus_matrix` | 51-68 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |
| `nonlinear_terms` | 75-93 | exact |  | page only |  |  |
| `torus_samples` | 96-116 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, Rnd01Main, Rnd18Main, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls, RoundingProducts |
| `exact_sums` | 119-137 | exact |  | page only |  |  |
| `add_sums` | 140-169 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, OutsideFactsV2, OutsideFactsV3, Rnd1bDefsA, Rnd2aDefsA, Rnd311Main, Rnd39Aux1, Rnd4aA, Rnd4aDefsA, Rnd4aDefsB, RoundingBalls |
| `up_double` | 172-174 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls, RoundingProducts |
| `norm_from_square` | 177-180 | exact |  | page only |  |  |

## plane/admissible_charge.py

| function | lines | kind | Lean theorem | state | points not in Lean, on the page | supporting files |
|---|---|---|---|---|---|---|
| `admissible_charges` | 41-173 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd3aDefsA, Rnd4aDefsA, Rnd5aDefsB, RoundingBalls |

## plane/check_bernstein.py

| function | lines | kind | Lean theorem | state | points not in Lean, on the page | supporting files |
|---|---|---|---|---|---|---|
| `check_patch` | 41-126 | exact |  | page with a proof by hand, no Lean |  |  |

## plane/check_dual.py

| function | lines | kind | Lean theorem | state | points not in Lean, on the page | supporting files |
|---|---|---|---|---|---|---|
| `check_patch` | 79-221 | exact |  | page with a proof by hand, no Lean |  |  |

## plane/patches_stage.py

| function | lines | kind | Lean theorem | state | points not in Lean, on the page | supporting files |
|---|---|---|---|---|---|---|
| `test_bernstein` | 35-46 | exact |  | page only |  |  |
| `test_dual` | 49-70 | exact |  | page with a proof by hand, no Lean |  |  |

## weights/class_certificates.py

| function | lines | kind | Lean theorem | state | points not in Lean, on the page | supporting files |
|---|---|---|---|---|---|---|
| `certified` | 13-31 | exact |  | page with a proof by hand, no Lean |  |  |
| `inside` | 34-36 | exact |  | page only |  |  |
| `apart` | 39-41 | exact |  | page only |  |  |
| `tail_classes` | 54-97 | exact |  | page with a proof by hand, no Lean |  |  |

## weights/functions.py

| function | lines | kind | Lean theorem | state | points not in Lean, on the page | supporting files |
|---|---|---|---|---|---|---|
| `real_upper` | 22-26 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `real_lower` | 29-33 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `_check_spline` | 42-66 | part, with a section |  | page with a proof by hand, no Lean |  |  |
| `check_weight_functions` | 69-108 | exact |  | page with a proof by hand, no Lean |  |  |
| `_derivative_hulls` | 119-136 | contract | yes | proved here |  | ArithModel, KitFloat, OutsideFactsV2, OutsideFactsV3, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd4aDefsA, RoundingBalls |
| `_inverse_t` | 139-143 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `_mixed_bound` | 146-153 | part, with a section |  | page with a proof by hand, no Lean |  |  |
| `decaying_enclosure` | 156-165 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `angular_enclosure` | 168-184 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `support_indicator` | 198-208 | exact |  | page with a proof by hand, no Lean |  |  |

## weights/tail.py

| function | lines | kind | Lean theorem | state | points not in Lean, on the page | supporting files |
|---|---|---|---|---|---|---|
| `TailEnclosures.area` | 47-49 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `TailEnclosures.velocity` | 51-53 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd4aDefsA, RoundingBalls |
| `TailEnclosures.gradient` | 55-57 | contract | yes | proved here |  | ArithModel, KitFloat, OutsideFactsV2, OutsideFactsV3, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd3aDefsA, Rnd4aDefsA, Rnd5aDefsA, RoundingBalls |
| `TailEnclosures.scaled_gradient` | 59-62 | contract | yes | proved here |  | ArithModel, KitFloat, OutsideFactsV2, OutsideFactsV3, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd3aDefsA, Rnd4aDefsA, Rnd5aDefsA, RoundingBalls |
| `tail_enclosures` | 98-235 | contract | yes | proved here |  | ArithModel, KitFloat, OutsideFactsV2, OutsideFactsV3, Rnd1bDefsA, Rnd2aDefsA, Rnd39Aux1, Rnd3aDefsA, Rnd4aDefsA, Rnd5aDefsA, RoundingBalls |
| `CertificateCells.coefficient_bounds` | 251-262 | contract | yes | proved here |  | ArithModel, KitFloat, Rnd1bDefsA, Rnd2aDefsA, Rnd3aDefsA, Rnd4aDefsA, Rnd5aDefsA, RoundingBalls |
| `certificate_cells` | 265-328 | contract | yes | one step in Lean, rest by hand |  | ArithModel, KitFloat, OutsideFactsV2, OutsideFactsV3, OutsideFactsV4, OutsideFactsV5, OutsideV5NormBoundMain, Rnd01Main, Rnd1bDefsA, Rnd200Main, Rnd201Main, Rnd2aDefsA, Rnd39Aux1, Rnd3aA, Rnd3aDefsA, Rnd400V2Main, Rnd401Main, Rnd419Main, Rnd420Main, Rnd4aDefsA, Rnd5aA, Rnd5aB, Rnd5aDefsA, Rnd5aDefsB, Rnd5aV2, RoundingBalls |
| `_pair_test` | 331-334 | part, with a section |  | page with a proof by hand, no Lean |  |  |
| `tail_tests` | 341-458 | contract | yes | proved here |  | ArithModel, KitFloat, OutsideFactsV2, OutsideFactsV3, OutsideFactsV4, OutsideFactsV5, OutsideV5NormBoundMain, Rnd01Main, Rnd1bDefsA, Rnd200Main, Rnd201Main, Rnd2aDefsA, Rnd39Aux1, Rnd3aA, Rnd3aDefsA, Rnd400V2Main, Rnd401Main, Rnd419Main, Rnd420Main, Rnd4aDefsA, Rnd5aA, Rnd5aB, Rnd5aDefsA, Rnd5aDefsB, Rnd5aV2, RoundingBalls |
