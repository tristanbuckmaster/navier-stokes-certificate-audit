# checks/mode_rule.py

The matrix of a cell is made with many given numbers. This file tests signs and sizes of these numbers before they are used; it computes no bound.
A *mode* is a pair (n,l) of whole numbers, l is its *block*. For each cell K and each mode a table of the data gives five lower bounds e, e_ω, a_ω, a_s, a_v for the coefficients of a quadratic form. They are formed by `all_cells` (`cells/mode_weights.py:33-43`) and depend on K, |l| and |l−n| only.
The *options* are free numbers: lengths, shares and factors of squares, and whole numbers that say from which block on a rule holds. Blocks are treated in *runs*, and each run has its own set of options.
A cell K resolves the modes with |n| ≤ J_K. The approximate field has finitely many *harmonics* (a,d); the d ≠ 0 that occur on K are the *shifts* of K.
The result, true or false for each of 13 tests, goes to `checks/mode_rule_stage.py`, which stops the run if one is false. Many pages of `cells/` name these tests as supplier.

## `mode_rule_tests` (lines 35-75)

**Assumes.**
- The table is the one that the leaves read, and the same operations on the same doubles give the same results. *Caller: `checks/mode_rule_stage.py:27`, `:30` uses the reader and the class that `cells/leaf_setup.py:409` uses. That all stages read one content of each data file is tested at `final.py:818`. Specification: IEEE 754.*
- The cells, with J_K and shifts, are those of the leaves. *Caller: `checks/mode_rule_stage.py:18`; the leaves read the same file at `cells/leaf_setup.py:382`.*
- The list of harmonics contains every harmonic of the model of every cell. *Caller: `checks/mode_rule_stage.py:19`, `:30`. Test: `cells/charges.py:245-246`.*
- `join` is the set of options of block 0, `other_runs` are the options of all other runs, `ported_runs` those of the other runs with ports. *Caller: `checks/mode_rule_stage.py:20-26`. Each block lies in exactly one run: test `data/read.py:926-928`.*
- Options that are tested in block 0 only are the same in all runs. *Test: `count/count.py:108-109`, for all options except the nine at `count/count.py:23`.* Of these nine, the row weights and the far closings are tested here in every run, the low reach of the ports in every run with ports. The raise of c with its last block, the cap of the lengths, the splitting of large cells and the root rule of the far closings are not tested here.
- The number d₈ is the one in use. *Caller: `checks/mode_rule_stage.py:29`. The leaves refuse an option of this name (`cells/leaf_setup.py:143-145`), so it is the fixed number 0.02 of `cells/charges.py:90` in both places.*
- The shifts of a cell are symmetric under d → −d; this is needed only to read test 9 for |d|. *Test: `assembly/index_checks.py:283-286`.*

**Concludes.** One output, a table; no argument is changed. The entry `passed` is true exactly if all 13 tests are true. Then the following holds. Let l\* be the last block, and R the largest J_K plus the largest |a| of a harmonic (a,d).

| no. | lines | a pass implies |
|---|---|---|
| 1 | 42-51 | For each cell of the mesh and all n, l with abs l ≤ l\* and abs n ≤ R: all five numbers are finite, e > 0 and a_ω ≥ 0. |
| 2 | 52 | For the same cells and modes: e_ω ≥ 0, before any cut at 0. |
| 3 | 53-56 | The levels, as the program uses them, are whole, increase strictly and end with l\*. The last resolved block of each cell is one of them, so it is at most l\*. Each cell has a column. The whole parts of the depths start with 0 and increase strictly; that the depths themselves are whole is not tested. |
| 4 | 57 | The numbers c and w₀ of the table lie at or above those of the options, by less than 10⁻¹⁵. |
| 5 | 58 | The numbers θ of the table and of the options differ by less than 10⁻¹⁵, and c < θ < 1 for the options. |
| 6 | 59 | The factors β and υ₀ of the table are > 0. |
| 7 | 60 | The list of shares, and the list for low blocks if there is one, has six numbers ≥ 0. The first two are > 0, and the exact sum is > 0 and ≤ 1 + 10⁻¹⁵. |
| 8 | 61-62 | 0 < θ_B < 1; the cap and the gain of the shifts' β are > 0; the added number is not < 0. |
| 9 | 63-64 | Every shift of every cell is smaller than the block t from which one common closing is used; so t ≥ 1. The least length η_min is > 0; gain and margin of the lengths and d₈ are not ≤ 0. |
| 10 | 65 | No run has ports that act on band modes. |
| 11 | 66-69 | In every run the table of row weights is missing, or it is in increasing order with weights ≥ 0. The rule for far closings is missing, or its first number is > 0 and finite. The reach p of the ports and the last block with low shares are ≥ 0. The switch for the common part is 0 or 1. |
| 12 | 70-71 | The two numbers p', L₀ for ports in low blocks are the same in all runs with ports as in block 0. |
| 13 | 72 | No cell in the table of error bounds has a bound for parts perpendicular to the polynomial model that is different from 0; "not a number" fails. |

*Not a number, infinity.* In tests 1 and 2 each such entry of the table makes test 1 fail. In 4, 5, 7 and in the far closings of 11 it cannot be turned into a fraction, and the program stops. A θ_B, a weight or a factor that is not a number fails. Two gaps remain, and neither gives a wrong claim:
- +∞ passes test 6, the row weights of 11, the cap, the gain and the added number in 8, and the lengths in 9. It does not pass for θ_B. For β and υ₀ the rerun of `checks/underflow.py:141-146` with the limit at `:206` excludes it if a cell has a shift, and otherwise they are not used. For η_min `assembly/index_checks.py:1019` stops, since ∞ has no fraction. For the row weights `assembly/index_checks.py:1078` demands a finite upper bound. The cap, the gain and the added number of β, and the gain and margin of the lengths, enter only as arguments of a minimum; its result is turned into a fraction later (`cells/leaf_data.py:88`, `assembly/index_checks.py:1028`).
- An added number in 8, or a gain, margin or d₈ in 9, that is "not a number" passes, because Python's minimum keeps the number before it. The first three enter `cells/leaf_data.py:88-89` and `:127-128` in the same kind of minimum, and there the cap, or a length ≥ η_min, remains. d₈ is 0.02.

*Not tested here:* that c > 0 (`cells/leaf_setup.py:182` does this), an upper limit for the five numbers (for a_ω: `checks/data_conditions.py:635-643`; for a_s no line tests the number itself. `cells/cell_form.py:770-787` needs a limit for a band mode; a later test gives it, `checks/side_conditions.py:616-622`, see conclusion 9 of `cell_range` on the page of `checks/underflow.py`; so it holds in a run that ended with PASS), and the second table of weights for low blocks. The leaves do not read that table; it is tested at `weights/stage.py:30`, `checks/clauses.py:433` and `checks/data_conditions.py:631`.

The table also has the answer of each test, the names of the failed ones, and the five minima of test 1. Nobody reads the minima.

**Computes.** Tests 1 and 2: for each of the five numbers the minimum over all cells of the mesh, 0 ≤ i ≤ l\* and 0 ≤ j ≤ l\* + R of the entry at |l| = i, |l−n| = j. The entries are the rounded sums that the leaves use, so the minimum of the rounded numbers is what matters. If one entry of a row is not finite, −∞ takes the place of its minimum. All other tests compare whole numbers, doubles with 0 or 1, or exact fractions. `Fraction(x)` is here always formed from the double x itself, not from its text.

**Why.** Tests 1 and 2: if |l| ≤ l\* and |n| ≤ R, then |l−n| ≤ l\* + R, so the entry was visited. A minimum that is finite and > 0 (or ≥ 0) over a finite list, in which −∞ marks each bad row, gives this for each entry. The leaves ask only for such modes. They read the table at resolved modes and at band modes (n,l) = (n'−a, l'−d) with |n'| ≤ J_K and a harmonic (a,d), and `cells/leaf_setup.py:216-217` refuses blocks above the last one of the cell. The other lines of the table repeat what is compared.

**Used by.** `checks/mode_rule_stage.py:30`. That all tests are true is demanded at `checks/mode_rule_stage.py:34` and at `final.py:157-159`. The conclusions are used in
- `cells/leaf_setup.py:226`, `:234`, where e_ω is cut at 0 (test 2), and `cells/leaf_setup.py:255-256` (test 12);
- `cells/charges.py:311-341` and `cells/leaf_data.py:267-272` (test 1), `cells/charges.py:325` (d₈ in test 9), `cells/charges.py:68-74` (test 13);
- `cells/leaf_data.py:362-366` (test 6), `:88-91` (test 8), `:123-130` and `:370-375` (test 9), `:228-240` (test 11), and `cells/suprema_stage.py:113-115` (test 6);
- `cells/mode_weights.py:26-43` (test 3: levels and depths increase strictly, so the search for the row is well defined; see the remark below), `cells/leaf_data.py:262`, `:294`, `:331` (test 5: the default weights θ − c and 1 − θ are > 0);
- `cells/budgets.py:89-104` (test 7) and `cells/cell_form.py:773`, `cells/band_closing.py:159-195` (θ_B in test 8, no ports on the band in test 10).

*Remark on test 3.* It looks only at the whole parts of the depths. So it shows −1 < D₀ < 1 for the first depth D₀, not D₀ = 0. If 0 < D₀ < 1, then for |l| or |l−n| equal to a level the search finds no row (place −1), and the last row is read. This does no harm: the leaves, the tests 1 and 2 here and the comparison at `weights/tail.py:415-422` use the same function, and `exterior/labels.py:101` finds its row by the same search. So what was tested is what is used. The page of `cells/mode_weights.py` says the same.

The tests 1 and 2 also serve the other places that ask for these weights: `checks/side_conditions.py:422` and `checks/underflow.py:156`, both with |l| ≤ l\* and |n| ≤ R.

No bound uses that the numbers in tests 4 and 5 are close to each other. c, w₀, θ of the table are read here, at `cells/leaf_setup.py:175-178`, `weights/tail.py:349-350` and `exterior/labels.py:128`, each time only in a comparison.

**Open.** Nothing.

## Other functions

| function | lines | class | remark |
|---|---|---|---|
| `_near_above` | 18-19 | part of `mode_rule_tests` | test 4: 0 ≤ x − y < 10⁻¹⁵ in exact fractions |
| `_shares_ok` | 22-24 | part of `mode_rule_tests` | test 7 for one list, in exact fractions |
| `_rows_ok` | 27-28 | part of `mode_rule_tests` | the row weights of one run in test 11; two pairs with the same block are allowed |
| `_far_ok` | 31-32 | part of `mode_rule_tests` | the far closings of one run in test 11 |
