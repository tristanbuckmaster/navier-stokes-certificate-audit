# plane/credit_matrices.py

This file proposes, for each patch on the plane z = 0, the two matrices H_t and L_t of the credit (what they must satisfy stands in `Audit/plane/check_bernstein.md`).
The idea: take test functions f(r)·(1 − z/H)^j, j = 1, …, 6, form their Gram matrix G in fractions and their moments Y in balls (they contain square roots), and round (1/(1+ε))·YᵀFᵀFY, a little less than YᵀG⁻¹Y, to doubles; F is close to an inverse Cholesky factor of G. L_t is a diagonal ≤ 0 that is meant to pay for the rounding.
**Nothing here has to be believed.** The stored matrices are tested as they are, by `check_patch` in `plane/check_bernstein.py` and in `plane/check_dual.py`; both verdicts are required (`plane/patches_stage.py:95-96`) before the matrices are stored (`plane/patches_stage.py:97`; `run`, conclusion 1, in `Audit/plane/patches_stage.md`). A failed test inside this file means that the patch is refused.
No doubles of this file enter a bound, except H_t and L_t themselves.

## `exact` (lines 30-33)

An exact function. It returns the fraction that is exactly the double v. If v is not a double, it is first rounded to one. For NaN and ±∞ Python raises an error, and there is no result. *Assumes* nothing. The callers use: value = v, if v is a double. Called at :71, 87, 99 for the proposal, and through `plane/patches_stage.py:37` at `plane/patches_stage.py:41-43`. There it makes the segments for `check_patch` in `plane/check_bernstein.py` from the doubles a·step, and compares both ends of the patch with the data. That the product a·step is not rounded away from the side of the cell is tested in fractions at `plane/patches_stage.py:65`. **Open.** Nothing.

## Other functions

| function | lines | what it is |
|---|---|---|
| `check_layers` | 36-43 | part of `patch_matrices`: tests that the layers of a segment fill [0, H] and have b > 0. The same is tested again at `plane/check_bernstein.py:65-71` and `plane/check_dual.py:109-114` |
| `plane_segments` | 46-60 | proposal: the sides on z = 0 of the cells below the patch, in order. Decided by `plane/patches_stage.py:60-66` (fractions) and again by `assembly/index_checks.py:1492-1526`, which also repeats the test that n is at most J in modulus |
| `_definite` | 63-66 | part of `patch_matrices`: exact integral of a polynomial |
| `_layer_table` | 69-72 | part of `patch_matrices`: exact sums of (1/b)·(difference of two values) over the layers |
| `patch_matrices` | 75-136 | proposal: G in fractions, Y in balls with 200 bits, then `_lower_form`. Decided by both functions `check_patch` (`plane/patches_stage.py:46, 70, 95-96`) |
| `_lower_form` | 139-170 | proposal: H_t, L_t as doubles, and ε, which is only recorded (`plane/patches_stage.py:98`). Decided by the same tests. That H_t is symmetric and finite and L_t = −diag(s) with s ≥ 0 is tested again where they are used (`assembly/final_map.py:361-365`) |
