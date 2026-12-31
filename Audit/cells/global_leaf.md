# cells/global_leaf.py

The quadratic form of the proof has 2k variables that belong to no cell: κ_0, …, κ_(k−1) and ζ_0, …, ζ_(k−1), the coefficients of the hold columns. The *global leaf* is the part of the form in these variables alone. It is diagonal and negative: −A·Σ|κ_i|² − D·Σ|ζ_i|².
This file makes it as a pair of matrices of doubles, H + L, that is not larger than the exact form. It also collects, for each cell, the charges that a mode outside the matrices has to pay.
`count/global_stage.py` stores both. The matrix goes to the last matrix of the count (`assembly/final_system.py:620-635`), the charges to the outer region (`exterior/labels.py:82-124`).
Everything runs on the host. Fractions are Python's exact fractions. RN is rounding to nearest, u = 2⁻⁵³. π₋ = 3.14159265358979 (line 24), which is smaller than π.

## `split_below` (lines 30-38)

**Assumes.** x is an exact fraction. *Caller: line 69; the coefficients are fractions by the contract of `global_coefficients` (`cells/charges.py:408-424`) and by line 58.* Nothing is assumed of its size. Conclusion 2 needs that Python turns a fraction into the nearest double, also near 0. *Specification: `Common/Assumptions.md`, section 8, L10; source of Python 3.13.* Conclusion 1 does not need it.

**Concludes.** Two outputs, doubles h and l. If the function returns:
1. h and l are finite, and h + l ≤ x as exact numbers.
2. h = RN(x). For every x, |l| ≤ u|h| or |l| ≤ 2⁻¹⁰⁷⁴. If |h| ≥ 2⁻¹⁰²¹, the first holds.

If x is too large for a double, Python stops with an error at the conversion. If conclusion 1 is false, the *test* at line 37 stops, and it is made in exact fractions.

**Computes.** h = RN(x), g = x − h exactly, l = RN(g). If l > g, then l is replaced by the next smaller double.

**Why.** Conclusion 1 is what line 37 tests. For 2 let D be half a unit in the last place of h, so |g| ≤ D.
- *|h| ≥ 2⁻¹⁰²¹.* Then D ≤ u|h|, and D is a power of two ≥ 2⁻¹⁰⁷⁴, so D and −D are doubles. Hence RN(g) lies in [−D, D]. A step down is taken only if RN(g) > g ≥ −D. The next smaller double is then still ≥ −D. So |l| ≤ D ≤ u|h|.
- *|h| < 2⁻¹⁰²¹, also h = 0.* The last place of h is 2⁻¹⁰⁷⁴, so D = 2⁻¹⁰⁷⁵ and |g| ≤ 2⁻¹⁰⁷⁵. Then RN(g) = 0; for |g| = 2⁻¹⁰⁷⁵ this is the rule for ties. If g ≥ 0, l = 0. If g < 0, the step down gives l = −2⁻¹⁰⁷⁴.

*What the callers need.* `make_global_leaf` needs conclusion 1. The reader of the matrix, `form_from_pieces` (`elimination/stored_forms.py:709-860`, called at `assembly/final_system.py:573`), needs |l| ≤ 2u|h| or |l| ≤ 2⁻¹⁰⁷⁴ for its conclusion 7 (page `elimination/stored_forms.md`). This is conclusion 2.

**Used by.** Line 69 (`make_global_leaf`). Conclusion 2 is used for the stored matrix at `assembly/final_system.py:573`.

**Open.** Nothing.

## `make_global_leaf` (lines 45-101)

**Assumes.**
- k is a positive integer, t > 0 and μ > 0. *Test: line 51, on the integer part of k and on exact fractions. That they are k, t and μ of the theorem is tested at `count/count.py:157-161`.*
- The options of block 0 have the constant c of the theorem. *Data check: `count/count.py:105-106` for all runs; the diagonal is tested again with this c at `count/count.py:174-180`.*
- `remainder_charges_of` gives the object with the error bounds of all cells and with the same free numbers υ_b, γ_o, γ_D, ell that the leaves use. *Its contract (`cells/leaf_setup.py`), and conclusion 3 of `free_numbers` (`cells/charges.py:174-238`).*
- `global_coefficients` returns, in exact fractions, A = cμ²/(4π₋) + B + Z/4, D' = 1/(4π₋t) + Z, B and Z, where B = Σ υ_b·e_b and Z = Σ (e_X/γ_o + x_D/γ_D) over all cells; a term is absent if its bound e_b, e_X or x_D is 0. *Contract at `cells/charges.py:408-424`.*
- No cell has an error p_X of the columns for ζ. *Test: line 60.*
- `global_columns` has two lists of numbers of variables, for κ and for ζ, in the numbering of block 0. *Caller: `count/global_stage.py:33`, with the result of `global_columns` (`count/global_stage.py:23-25`), which takes them unchanged from the index of block 0. Their lengths: test at line 73. Their values: test at `count/count.py:183` against the index.*
- `deactivated_charges`(K, n) bounds the charges of a mode with first index n; without n, for all n; with n = 0, for all |n| ≤ N if the cell has a long part with bound N, and for all n if it has none. *Contract at `cells/charges.py:392-406`.*
- A cell has at most one long part. *Data check: `checks/clauses.py:917-923`.* The minimum at line 97 would also be right for several.
- The box of each cell holds doubles. *Data check: `data/read.py:841-844`.*

**Concludes.** One output, a new table with seven entries. The object with the free numbers may store entries for cells; no argument is changed. If the function returns:
1. `H`, `L`: diagonal 2k×2k matrices of doubles, all other entries exactly 0. As exact numbers H_ii + L_ii ≤ −A for i < k and H_ii + L_ii ≤ −1/(4π₋t) for i ≥ k. So the form of H+L is at most −A|κ|² − |ζ|²/(4π₋t), and this is at most the exact form with π in place of π₋.
2. `ids`: the k numbers for κ, then the k numbers for ζ. `keys`: ("kappa", i), then ("zeta", i), for i = 0, …, k−1, in the same order.
3. `par`: the options, with k, t and μ. `terms`: the four fractions A, 1/(4π₋t), B, Z as text without rounding. They are for the record; the count tests `par` and not `terms`.
4. `charges`: arrays with one row for each cell, all in the increasing order of the cells.
   - `cell`, `box`, `ell`: the cell, its box, its length ell, unchanged;
   - `charges`: three doubles, valid for every n; `gD`: the number γ_D, **not** contained in `charges`;
   - `charges_low`: three doubles, valid for all |n| ≤ `n_low`;
   - `n_low` = the smaller of N and 10⁶, or 10⁶ if the cell has no long part;
   - `lb`: the last block with hold columns.

*What the readers need, and tests of their own.* The count computes A and 1/(4π₋t) again in fractions from the free numbers and the error bounds and tests conclusion 1, the zeros, `keys` and `ids` for the stored arrays (`count/count.py:152-184`, called at `count/count.py:237`). The outer region tests that ell is the length used for the suprema, that ell > 0, that `charges_low` ≤ `charges`, and that the largest n that stands for all larger ones pays the larger charge (`exterior/labels.py:87`, `exterior/labels.py:113`). It adds γ_D itself for l ≤ `lb` (`exterior/labels.py:124`). Its result carries a digest of the arrays, compared at `count/count.py:194`.

**Computes.** Exact fractions up to `split_below`. The number D' − Z is formed, and the *test* at lines 59-63 demands that it is exactly 1/(4π₋t). The rest is copying, in the order of the sorted cells. The arrays of charges are doubles from `cells/charges.py`; no further rounding.

**Why.** −1/(4π₋t) ≤ −1/(4πt), because π₋ < π, and the same for the first term of A. B and Z ≥ 0 are the parts of the errors of the hold columns that the cells do not pay. The errors e_X and x_D belong to the columns for κ only, so they are taken away from D' (section `global_coefficients` on the page of `cells/charges.py`). The cap 10⁶ only makes `n_low` smaller; for |n| above it the larger charge is taken.

**Used by.** `count/global_stage.py:33`. The shapes are tested at `count/global_stage.py:34`, that `lb` is one integer at `count/global_stage.py:41`. Readers of what is stored: `assembly/final_system.py:620-635` (H, L, keys), `count/count.py:316-319`, `count/count.py:339`, `exterior/stage.py:29`, `checks/clauses.py:506`.

**Open.** Nothing.

## Other functions

| function | lines | class | remark |
|---|---|---|---|
| `_no_fixed_error_columns` | 41-42 | part of `make_global_leaf` | true if no cell has a bound p_X that is not 0; "not a number" counts as not 0, so the test at line 60 fails |
| `BLOCK_OF_OPTIONS`, `PI_BELOW`, `N_CAP` | 21, 24, 27 | constants | block 0; π₋ as an exact fraction, the same as at `cells/charges.py:29` and `count/count.py:17`; 10⁶ |
