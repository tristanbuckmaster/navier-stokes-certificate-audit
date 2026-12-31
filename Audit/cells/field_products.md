# cells/field_products.py

The matrix of a cell contains integrals ∫∫ r^(1+x)·f·b_j·c_l·b_j'·c_l' dr dz, where f is one component of the model field, given by polynomial coefficients. This file makes these integrals as ball matrices. It also holds two fixed tables (the stretching form and the curl) and a rule for scales.
The results go to `cells/cell_form.py`; the scales go to `cells/elimination.py`, `cells/block_leaves.py` and `cells/block_zero.py`.
*Notation, as on the page of `cells/cell_geometry.py`.* The cell is [r₁,r₂]×[z₁,z₂]. L(r) = r if r₁ = 0, else L = 1. b₀, b₁, … are the polynomials in r, orthonormal for the weight L. c₀, c₁, … are those in z for the weight 1. p₀, p₁, … are the polynomials in r, orthonormal for the weight 1 (Legendre). X is the variable that runs from −1 to 1 on the interval. u = 2⁻⁵³.
*Arb matrices.* The matrices of X and r in the basis b are cut off: only the corner of size N×N is stored. *Encloses:* `Audit/Common/Words.md`, section 2. *Ball matrix, "no report":* see the page of `arith/backends.py`.

## `triple_table` (lines 15-26)

**Assumes.**
- `basis` is an `IntervalBasis` of size N for an interval with weight L; its `I` and `X` enclose the N×N corners of the identity and of multiplication by X; `length` encloses the length h of the interval. *Caller: lines 45-46 with the objects of line 37 and 38; `cells/cell_form.py:1055-1057`. Contract of `IntervalBasis.__init__` (`cells/cell_geometry.py:106-120`).*
- `weight` is the corner of the multiplication by w, where w = 1, r or r². For r² it is the product of two corners. *Caller: line 44 (I, R or R·R), line 46 (I), `cells/cell_form.py:1056` (I or R).*
- d = `degree` ≥ 0, n_in + d ≤ N, and n_out ≤ N−1. *Caller: N = Q+2d+6 here (line 35), and the calls of `__call__` have n_in ≤ Q+1, n_out ≤ Q+d+3. At `cells/cell_form.py:1056`: n_in = 1, N = 2d+Q+6, n_out = max(d+2, Q+1).* If n_in or n_out were larger than N, the index would stop the program; for n_in + d > N or n_out = N the table could be wrong without notice.
- Arb encloses the exact result of each operation. *Specification: `Audit/Common/Assumptions.md`, section 5, Arb.*

**Concludes.** One output, an Arb matrix with n_out·n_in rows and d+1 columns. The entry in row j·n_in + j' and column n encloses ∫ L·w·p_n·b_j·b_j' over the interval. Nothing else is changed; the working precision is set back.

**Computes.** With 256 bits: P₀ = I, P₁ = X, n·P_n = (2n−1)·X·P_(n−1) − (n−1)·P_(n−2). Then the entry (j, j') of w·P_n·√((2n+1)/h).

**Why.** p_n = √((2n+1)/h)·P_n(X). Column j' of a product of corners is right as long as the degree before the last factor is ≤ N−1; here it is at most j'+n−1 ≤ n_in+d−2. So P_n·b_j' has degree ≤ n_in−1+d ≤ N−1 and lies completely inside the corner. Hence in the last product only row j of the corner of w has to be right. For w = 1 and r it always is. For w = r² it is a sum over the degrees up to j+1, and j+1 ≤ n_out ≤ N−1.

**Used by.** Lines 45, 46; `cells/cell_form.py:1056` (coefficients of r̂·p_n for the hold columns, r̂ = r/L; there b_0 is a constant, and the result is divided by it).

**Open.** Nothing.

## `FieldMultiplier.__init__` (lines 33-39)

It stores the arithmetic, the degree d, a flag "r₁ = 0", two bases and an empty store for tables. N = Q+2d+6. `R` is the basis on [r₁, r₂], with L = r exactly if r₁ = 0. `Z` is the basis with weight 1 on [0, H] with H the double z₂−z₁. This is the basis c_l moved by z₁, so the integrals are the same. *Assumptions.* 0 ≤ r₁ < r₂ and z₁ < z₂ (*data check: `cells/skeleton.py:29-30`, `cells/mesh.py:73-77`*). H is exactly z₂−z₁ (*test: `cells/cell_geometry.py:208-210`, for the same box, before any leaf is finished*). *Callers.* `cells/cell_form.py:1302` with ball arithmetic. `cells/cell_form.py:745` and `cells/band_closing.py:373` with plain doubles, for proposals. The objects are kept in the store `MULT_CACHE` under a key with the rule of products, r₁, r₂, H, d and Q (`cells/cell_form.py:1298`), which are all numbers that enter. The flag is read at `cells/cell_form.py:471` and `cells/cell_form.py:1053`. Open: nothing.

## `FieldMultiplier.__call__` (lines 48-61)

**Assumes.**
- The arithmetic is a `BallBackend`. *Caller: `cells/cell_form.py:1302`, with the object made at `cells/block_leaves.py:276` or `cells/block_zero.py:395`.* With `FloatBackend` (`cells/cell_form.py:746`, `cells/band_closing.py:376`) **nothing is claimed**; the results are weights and proposals.
- `f` is an array of n_f × (d+1) × (d+1) numbers. Entry (i, a, c) is the coefficient of p_a(r)·p_c(z) in the i-th function, where in z the same polynomials are meant for [z₁, z₂]. *Caller: the arrays are reshaped to this size at `cells/cell_form.py:271, 289, 718, 721`. At `cells/cell_form.py:873-875` they are joined; d is read there from the first harmonic (`cells/cell_form.py:1296`), and the data check `count/models_check.py:99-102` gives the shape of each model.* No line of this function tests the shape. That the coefficients belong to these polynomials is the format of the models.
- The entries of `f` are finite. *Data check: `count/models_check.py:99-102`, demanded at `:138-139`; item 7 of `check_cell` in `Audit/count/models_check.md`.* This function does not test it, and it is needed only so that conclusion 1 speaks about the function that is meant. For an entry that is not finite `data` gives the radius 0 and a high word that is not finite; no radius shows it at this place. The product after it does: its radii are then not all finite, if there is no report and it has at most 2,000,000 columns (`BallBackend.data`, conclusion 2, and `BallBackend.mm`, conclusion 3).
- n_in + d ≤ N, jr ≤ N−1, jz ≤ N−1 for N = Q+2d+6. *Caller, with q ≤ Q−2:*
  - `cells/cell_form.py:272, 290`: n_in = jr = jz = Q+1;
  - `cells/cell_form.py:718, 721` and through them `cells/cell_form.py:822`: n_in = Q+1, jr = Q+d+3, jz = Q+d+1;
  - `cells/cell_form.py:875`: n_in = q+1, jr = max(q+d+3, Q+1), jz = max(q+d+1, Q+1).
- x is 0 or 1. *Caller: the default 0 at `cells/cell_form.py:290, 721`; 0 or 1 at `cells/cell_form.py:272, 718, 875` (878-879 there; 295, 1109).* Every other value would count as 0 or 1, by its truth.
- The two inner lengths of each product are equal. *Both are d+1 by lines 49, 55, 56 (the columns of the tables, and `terms`).* For d+1 ≤ 160 `mm` takes its short way, and there the lengths are also tested without rounding up: `arith/balls.py:1082`. *d ≤ 100: data check `checks/data_conditions.py:1747`, `models_verdict`.*
- Contracts of `table_of`, `BallBackend.data`, `BallBackend.mm`, `BallBackend.view`, and no report. *As on the page of `arith/backends.py`; the fault word is read at `cells/block_leaves.py:377, 435` and `cells/block_zero.py:423` before a result is recorded.*

**Concludes.** One output, a ball matrix of n_f × (jr·jz) × n_in² entries, complex if `f` is. Changed is also the store of tables of the object: it gets the two tables for (n_in, jr, jz, x), if they are new.
1. The entry (i, j·jz + l, j'·n_in + l') encloses ∫∫ r^(1+x)·f_i·b_j·c_l·b_j'·c_l' dr dz over the cell.
2. For fixed (i, j', l') these are the coefficients of the function r̂·r^x·f_i·b_j'·c_l' in the basis b_j·c_l, with r̂ = r/L. The callers with large jr, jz use that nothing is cut off: the degree in r is at most j'+d+2 (j'+d+1 if r₁ = 0), and in z at most l'+d.
3. There is no complex conjugate in the integral. `f` is not changed.

Both cases r₁ = 0 and r₁ > 0, and both values of x, are covered.

**Computes.** T_r = `triple_table` in r with the weight w = r̂·r^x, and T_z in z with w = 1, both as ball matrices of doubles. Then two ball products with inner length d+1: first Σ_a T_r[(j,j'), a]·f_i[a, c], then Σ_c T_z[(l,l'), c]·(first result). Then the entries are put in another order. The radii contain all roundings. The low words of all four factors are small (`Audit/Common/Words.md`, section 2): by `BallBackend.table`, by `BallBackend.data`, and by `BallBackend.mm` for the first result. So the one-pass sum, which `mm` takes for more than 2,000,000 columns, is covered too.

**Why.** L·r̂·r^x = r^(1+x). f_i is a finite sum of p_a(r)p_c(z), and each integral is a product of one in r and one in z. The order of the entries: after the second product the axes are l, l', j, j', i; they are moved to i, j, l, j', l'. `triple_table` was compared with numerical integration in a small separate program, for r₁ = 0 and r₁ > 0, x = 0, 1 and three sizes (Q = 7, d = 5); the differences were below 10⁻¹³.

**In Lean.** `FieldMultiplier.__call__.contract` (`field_products.lean`) is about lines 53-61. It gives conclusions 1 and 2, with the two products as parameters that enclose. `__call__.contract_backend` is the same for the call of the program, `BallBackend.mm` of `arith/backends.lean`, for real and complex f. It assumes that the tables of moduli of `ar` fit (`BackendFits`; supplier: the maker of `ar`, and `ModuliPlan.__init__`, `device_struct`; see `arith/residue_product.md`, `ModuliPlan.device_struct`, Open). It models the short way with the switch value "two_pass". The tables T_r and T_z of lines 41-46 are hypotheses: that they enclose the integrals of `triple_table`, which has no Lean. So are the facts on the bases that conclusion 2 uses. `__call__.exists_backend` shows a run of the model with the mark off only if both products take the short way. The model leaves the mark open where a factor fails the test of the low words; that the factors of the program pass it is by reading.

**Used by.** Certified: `cells/cell_form.py:272, 290, 875`, and `cells/cell_form.py:718, 721` when called from 822 there. Proposals: `cells/cell_form.py:718, 721` when called from 746 there, `cells/band_closing.py:376`.

**Open.** Nothing.

## `_lg_table` (lines 73-82)

Exact. It returns an array A of 9×3×9 doubles. For g = 3a+b let E_g be the 3×3 matrix with a single 1 in place (a, b), and let e_c be the unit vectors. Then A[g, c, ·] is the matrix [E_g e_c]_× − ½·[e_c]_×·E_gᵀ, written row by row, where [w]_× is the matrix of y ↦ w × y. So for every 3×3 matrix G and every vector c, L_G c = [Gc]_× − ½[c]_×Gᵀ has the entries Σ_(g,c') G_g·c_c'·A[g, c', ·]. The table is made with the opposite sign of both parts, because `_cross_matrix`(w) is −[w]_×. All entries are 0, ±½ or ±1: the first part is not 0 only if b = c, the second only if b ≠ c. So no sum of two numbers that are not 0 occurs, and the doubles are exact. *No assumptions.* The table was made again from the definition in a small separate program. *Used* once, when the file is loaded (line 85, `LG_TABLE`); read at `cells/cell_form.py:272` and `cells/cell_form.py:709`, both times with the axes in the order (entry of the result, c, g). Open: nothing.

The other fixed table, `CURL` (line 88), has 3×9 entries: the entry (i, 3a+b) is ε(i, b, a). It is applied to the gradient s with s_ab = (derivative in direction b of the component a), so it gives ω_i = Σ ε(i, b, a)·s_ab, the vorticity. Its entries are 0 and ±1. It is read at `cells/cell_form.py:394, 710, 1113`.

## `column_weights` (lines 91-96)

**Assumes.**
- `diagonal` is an array of doubles, real or complex, with n numbers in the last axis; there may be axes before it. 0 ≤ `first` ≤ `stop` = n. *Caller: all calls below; `stop` is always the length, and the difference is the number of added columns, possibly 0.*
- The square root of the library is right up to a factor 1±2⁻¹⁰. *Specification: `Audit/Common/Assumptions.md`, section 5, first row (rounded once); this is far more than needed.* Only the size of the scales depends on it.

**Concludes.** One output, a new real array v of the same shape. The input is not changed.
1. For i < `first`: v_i = RN√|Re d_i|. It is ≥ 0, and 0 is possible.
2. For `first` ≤ i < `stop`: v_i = max(RN√|Re d_i|, 2⁻⁸).
3. If Re d_i is infinite, v_i = +∞. If Re d_i is not a number, nothing is claimed about v_i. The imaginary part is never looked at.

*What the callers need.* The numbers v_i are only sizes from which powers of two are made, by `pow2_exponent` (`arith/front.py:100-102`). For v ≤ 2⁻¹⁵⁰ and for "not a number" that function gives the exponent 0. So the scales 2^e are positive and finite also where v_i is 0. Every choice of positive scales is allowed: a bound with bad scales is only worse, and the callers test that it is finite (`arith/front.py:478`, `cells/elimination.py:247`, `cells/elimination.py:323`). The floor 2⁻⁸ is for the added data columns, whose diagonal may be 0 or tiny; without it a radius in such a column would cost much on the other unknowns.

**Computes.** Modulus of the real part, square root, and for the last places the maximum with 2⁻⁸.

**Why.** Read off. Conclusion 3 does no harm: the scale is then 2⁰ = 1 or some other power of two, and that is allowed. That a diagonal entry is not a number has to be noticed from the matrix itself, as with any other scale; this function supplies nothing for it. What the exponent function gives for v = +∞ is on the page of `arith/front.py`.

**Used by.** Scales for a bound of the radii: `cells/elimination.py:198, 240, 317, 393, 532`, `cells/block_zero.py:242`. Scales for an elimination: `cells/elimination.py:535`, `cells/block_leaves.py:373`, `cells/block_zero.py:414`. Only `cells/elimination.py:317` uses the size of v, for the loss by underflow; see the section `batch_from_ball` there.

**Open.** Nothing.

## Other functions

| function | lines | class | remark |
|---|---|---|---|
| `FieldMultiplier._tables` | 41-46 | part of `FieldMultiplier.__call__` | the tables T_r and T_z as ball matrices; in r with the weight 1 or r if r₁ = 0, and r or r² if r₁ > 0, for x = 0 or 1 |
| `FieldMultiplier.__call__.to_rows` | 58-59 | part of `FieldMultiplier.__call__` | only the order of the entries |
| `_cross_matrix` | 64-70 | part of `_lg_table` | the matrix of y ↦ y × w, that is −[w]_× |
| `FLOATS`, `MULT_CACHE`, `MULT_CACHE_SIZE` | 10-12 | global values | the arithmetic with plain doubles; the store of `FieldMultiplier` objects and its size 8. Entries are taken out at `cells/cell_form.py:1299-1301`, `cells/block_leaves.py:273-275`, `cells/block_leaves.py:743` |
| `LG_TABLE`, `CURL` | 85, 88 | constants | see `_lg_table`; nobody writes into them |
