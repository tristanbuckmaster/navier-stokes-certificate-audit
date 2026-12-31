# orbit/cell_grid.py

The grid of cells on which integrals ∫ G dμ, dμ = R² dR dx, are replaced by Gauss sums. The variables are t = R/(R+L₀) in [0, 1] and x in [0, 1], the cosine of the polar angle.
A grid object stands at one cell [t_i, t_{i+1}] × [x_j, x_{j+1}] with N₁ × N₂ Gauss nodes. It gives four things there: the values of the basis functions at the nodes (`table`), the values of x, 1−x², R, the phase functions and the cut-off χ at the nodes (`node_ball`), the polynomial degree that the rule must reach (`weight_rule`), and the weights (`weights`).
Every number is computed as an interval of the library Arb with 300 bits and goes to the card as a ball of doubles.
The results go to the pairings, norms and suprema of the stages defect, second model, adjoint, norms and projected defect.

**Notation.** A line number without a file belongs to this file, or to the file named last before it in the same item. u, η, RN, "encloses" and "small" as in `Audit/Common/Words.md`, sections 1 and 2. In all balls of this file h is finite (test :37; for x, q and c0 to c3 the test `arith/balls.py:278`). The test |l| ≤ RN(u|h|) alone does not make l small near 0. It does so together with r ≥ |z−h−l| + 2η (the second payment there). "L4", "L12" and so on are entries of `Audit/Common/Assumptions.md`, section 8. D = R d/dR = t(1−t) d/dt. L₀, r_c, β are the constants of the field that is given to the grid; d(t) = L₀²t² + r_c²(1−t)².

**Dry run.** A new grid only notes which tables are needed (`job`). `fill` computes them; after that each request gives the numbers. A table that was not noted is computed when it is asked for.

There is **no range monitor** in the stages that use this file. So the conclusions carry the loss of small numbers.

**State.** No proof is outstanding on this page. Nothing is open. Settled by documents: the copy to the card (L12, `on_card`; the limits of these documents are named there) and the order of the results of a pool (P5, `fill`). Settled by sources: the way of an error out of a pool (N18) and of arrays between processes (P5), `float` of an Arb number (L3), the width of the Arb intervals for callers that use only the high word (L4, `radial_node_values`, `node_ball`). The derivatives of χ need no further test: `node_ball`, conclusion 5.
The section `fill` was read a second time on 29 December 2026: against the source, with its four callers and the stores of `orbit/tables.py` and `orbit/bases.py`, the argument done again. No error was found. The second reader also read the source of the pool in Python 3.13.13: a result is written to the place of its argument, and the first error is raised again by `get`. That is source, not a document. Not checked in this reading: the other sections, and the web page of the Python documents.

## `on_card` (lines 27-29)

**Assumes.**
- `a` is an array of numbers, or a list that NumPy turns into one. With the option `dtype`, the numbers can be written in that type without error. *Callers: the option is used at `defect/projected.py:603, 647, 658, 669` and `adjoint/adjoint_defect.py:380`, always for whole numbers in 64 bits.*
- NumPy's `ascontiguousarray` and PyTorch's `as_tensor` change no number. *Specification: `Audit/Common/Assumptions.md`, section 8, N32 and N4.*
- The card gets the numbers that stood in host memory at the moment of the call, also if this memory is freed or used again directly after the call. *Specification: L12, the part on ordinary memory; documents of CUDA and PyTorch.*
- Work given to one stream is done in order. *Specification: `Audit/Common/Assumptions.md`, section 3.* All work of these stages runs on the default stream: the program makes other streams only at `cells/block_leaves.py:277`, `elimination/block.py:274` and `elimination/factor.py:536`, and no file of `orbit/`, `defect/` or `adjoint/` names a stream (searched).

**Concludes.** One output: an array on the current card with the same numbers in the same order, and the same shape (a single number becomes an array of length 1). `a` is not changed.

**Computes.** Nothing. It makes the array contiguous and starts a copy with the option "do not wait". The source is ordinary memory of the host, not page-locked memory; in most calls it is a temporary array that is freed as soon as the function returns.

**Why.** There are three steps, and none of them rounds.
1. *Without gaps.* The first step gives an array with the same numbers, in the same order and shape, without gaps; a single number becomes an array of length 1. It is `a` itself or a copy.
2. *As an array of PyTorch.* Without `dtype` the type stays, and with it every number, also ±∞ and "not a number". With `dtype` the numbers are whole numbers that fit into 64 bits, so they stay too.
3. *To the card.* The result is a new array there. By the assumption L12 it gets the numbers that stood in host memory at the call, whatever happens to this memory afterwards. The copy may still be running when the function returns. But all later work that reads the array runs on the same stream, so it begins after the copy.

`a` is only read. ∎ (given L12: that the copy brings the right numbers is assumed here, not shown)

*What rests on L12.* The copy does not wait and its source is ordinary memory that is often freed at once. By L12 the call returns only when the source has been read. The documents say it, but one is a minor version newer than that of the certified run and others are less firm ([limits](../Common/Sources.md#l12)). No checksum follows: if the copy came too late, tables, weights or keys on the card would be wrong without a message, and every table and every weight goes this way. Leaving out the option would make this independent of the documents.

**Used by.** This file :42, 189. `orbit/box.py:49, 53, 54, 409, 499, 843, 844, 1084`; `orbit/suprema.py:87, 113, 217`; `orbit/torus.py:34, 35, 55`; `orbit/defect_program.py:280, 281, 282, 383, 397`; `adjoint/adjoint_defect.py:246, 248, 365, 380, 385, 386, 389, 437, 473, 485, 598`; `adjoint/norms.py:222, 223, 224, 239, 302`; `adjoint/second_model.py:119, 181, 182`; `defect/projected.py:59, 391, 467, 515, 516, 519, 569, 603, 614, 628, 647, 649, 656, 657, 658, 669`.

**Open.** Nothing.

## `ball_on_card` (lines 32-42)

**Assumes.**
- (hi, lo, rad) at one place encloses the number z that the caller means. *Callers: :188, :244 (from `radial_node_values`) and :297 take the triples of `arb_to_ball` (`orbit/tables.py:66-72`), conclusion 1 there. The call `orbit/cell_grid.py:225` is explained in `node_ball`. `orbit/box.py:281` takes a triple of `rational_to_ball` (`arith/balls.py:203-220`).*
- `on_card` copies without change. *This page.*

**Concludes.** One output, a ball for each place, on the card, or no result. If the call returns:
1. All hi are finite, |lo| ≤ RN(u|hi|), and rad ≥ 0 or +∞. *Test :35-41; the three arrays must hold doubles; "not a number" fails in each part.*
2. The ball encloses the same numbers as the triple.
3. "l is small" holds if the triple comes from `arb_to_ball`, because there |z−hi−lo| + 2η ≤ rad (its conclusion 1). It holds for `rational_to_ball` and for :225, because there |lo| ≤ u|hi|.

The three arrays must have one shape; otherwise the call stops. Empty arrays pass and give an empty ball.

**Computes.** The tests and a copy. The product u·|hi| in the test is exact for hi = 0 and for |hi| ≥ 2⁻⁹⁶⁹. Below that it is rounded and can be too large by η/2.

**Why.** Item 1 is the test. Item 3: if |hi| ≥ 2⁻⁹⁶⁹ or hi = 0, the test gives |lo| ≤ u|hi|. Otherwise the second form of "l is small" is needed; the radius of `arb_to_ball` is at least |z−hi−lo| + 2η. ∎ (given the contracts of the two makers)

**Used by.** This file :188, 225, 244, 297 (twice); `orbit/box.py:281`.

**Open.** Nothing.

## `radial_node_values` (lines 45-69)

**Assumes.**
- The argument is (a, b, n, L₀, r_c, β) with 0 ≤ a < b ≤ 1, n ≥ 1, finite numbers, L₀ > 0, r_c > 0. *Callers: :242 and `orbit/defect_program.py:394-395`, with a cell of the grid (`CellGrid.__init__`, conclusion 1). Data checks: `data/format.py:96` and `data/read.py:239`.*
- `gauss_nodes(a, b, n)` gives intervals that contain the Gauss nodes; these lie strictly between a and b. *Contract of `gauss_nodes` (`orbit/tables.py:85-91`).*
- `arb_to_ball` turns an interval into a triple that encloses each number of it. *Its contract (`orbit/tables.py:66-72`), conclusion 1.*

**Concludes.** One output, a dictionary with five arrays of shape (3, n). Column i of each array is a triple (hi, lo, rad) that encloses the exact value at the node t_i:

| name | exact value |
|---|---|
| r | R = L₀t/(1−t) |
| K | β·R²/(R²+r_c²) |
| K1 | DK = 2β·R²r_c²/(R²+r_c²)² |
| K2 | D²K = 4β·R²r_c²(r_c²−R²)/(R²+r_c²)³ |
| Z0 | β·r_c²/(R²+r_c²) = β−K |

Nothing is changed. If an interval were infinite, hi would not be finite and `ball_on_card` (:244) would stop. The width of the intervals is no conclusion. `defect/ranges.py:356` uses the high word of R alone and needs a relative error of 10⁻¹⁰. *Specification: `Audit/Common/Assumptions.md`, section 8, L4; a count in the source of FLINT 3.6.0 gives a radius below 2⁻²⁶² of the number.*

**Computes.** With c = R²/(R²+r_c²) and e = r_c²/(R²+r_c²), all in Arb with 300 bits: K = βc, K1 = 2βce, K2 = 4βce(e−c), Z0 = βe.

**Why.** c+e = 1 and Dc = 2R²r_c²/(R²+r_c²)² = 2ce, so De = −2ce. Then D(2ce) = 2(2ce·e − c·2ce) = 4ce(e−c). No divisor is 0, because R²+r_c² > 0 and t < 1. ∎

**Used by.** `node_ball` (:242, names r, K, K1, K2, Z0); `orbit/defect_program.py:394-395` asks for it in the dry run. `defect/ranges.py:356` reads the stored results, only the high words of R.

**Open.** Nothing.

## `CellGrid.__init__` (lines 82-131)

**Assumes.**
- `fields` is a list with at least one scalar in all; the breaks of all spaces are finite and strictly increasing, from 0 to 1 in t and, after the cut in half, in x. *Data check: `data/read.py:143-149`, called at :156 and :165-173; a constant direction has the breaks 0 and 1 (:155, :164).*
- `refine_breaks` returns a sorted list without repetition that contains all breaks given to it. *Contract of `refine_breaks` (`orbit/polynomials.py:184-197`), conclusion 1.* No conclusion of this page needs the number of the points that it adds. **Other pages do need it:** `defect/defect.md`, `defect/projected.md` and `adjoint/second_model.md` count cells or additions with it. They must take it from conclusion 3 there: at most 45 points for ratio 1.5 and at most 101 for 1.2, if the first break after 0 is ≥ 10⁻³ and the last cell has a width ≥ 10⁻⁵.
- χ, if given, is the B-spline with knots KT, degree d, coefficients C. No knot is "not a number". *Data checks: `data/read.py:563-574`, `data/field_guards.py:51-59`.* The first test below would not see it surely.
- `spline_pieces` gives for a cell between two neighbouring knots the exact polynomial of this B-spline. *Its section on the page `orbit/polynomials.md` concludes it.* It stops if the number of coefficients is wrong (:153) or if a cell does not lie between two neighbouring knots.
- The constants L₀, r_c, β in `par` are those of the field. *Caller: `orbit/box.py:884`, `adjoint/adjoint_defect.py:589`, `adjoint/norms.py:267`, `defect/projected.py:464`; that all fields of one grid have the same constants is their duty.*

**Concludes.** The new object. If the call returns:
1. `t_breaks` and `x_breaks` are strictly increasing doubles from 0 to 1 (*test* :95-100). There are at least two radial cells. `t_breaks` contains all breaks in t of all fields and all knots of χ, `x_breaks` all breaks in x. So on each cell each field is made of one polynomial piece of each basis function. `t_cells` and `x_cells` are the pairs of neighbours; together they cover [0, 1] × [0, 1].
2. *With χ:* the knots are sorted, begin with exactly d+1 zeros and end with exactly d+1 ones (*test* :110-117). Inner knots are repeated at most d−2 times and 0 ≤ C ≤ 1 (*test* :118-122; "not a number" in C fails). Hence d ≥ 2, χ has two continuous derivatives in t, and 0 ≤ χ ≤ 1.
3. *With χ:* `chi_pieces[i]` is the exact polynomial of χ on the radial cell i, with rational coefficients. `chi_class[i]` is 0 if it is the polynomial 0, 1 if it is the polynomial 1, and 2 otherwise. This decision is exact. The first cell has class 0, the last has class 1, and the classes come in the order 0, …, 0, 2, …, 2, 1, …, 1, where class 2 may be missing (*test* :126-131). So χ(R) = 0 up to the left end of the first cell whose class is not 0, and this end is a break > 0.
4. *Without χ* (stages second model and projected defect): all classes are 0, `chi_degree` is 0, and there is no `chi_pieces`; a request for values of χ would then stop.
5. Other fields: `par`, `m`, `weight_degree_inner` = nw, `nq`, `chi`, `chi_degree` = d; the stores `cache` and `jobs` are empty; `dry` is True.

The bound for κ (`kappa_bound`) is **not** set here. *It is set at `orbit/box.py:885`, `adjoint/adjoint_defect.py:596`, `adjoint/norms.py:273`. `defect/projected.py` does not set it and never asks for κ.* The numbers of the keys are set by `number_keys` in the callers.

The options: ratio 1.5 or 1.2 (1.2 at `defect/defect.py:466` for the passes S and F, and at `adjoint/second_model.py:214`; otherwise 1.5). nw = 16 for the passes L and N (`defect/defect.py:467`), otherwise 8 (`defect/projected.py:464`, `orbit/box.py:874`, `adjoint/second_model.py:157, 174`, `adjoint/adjoint_stage.py:22, 113`, `adjoint/norms_stage.py:78`). No conclusion depends on their values.

**Computes.** Unions of sets of doubles, the refinement in t only, comparisons. The refinement rounds, but the new points are only extra breaks. The knots of χ are turned into doubles; they are doubles already.

**Why.** Item 1: a sorted list of a set has no repetition, and refinement keeps the old breaks. Item 2: at a knot repeated μ times a spline of degree d has d−μ ≥ 2 continuous derivatives; the B-splines are ≥ 0 with sum 1. The numbers of zeros and ones are exact because the knot after the first d+1 is > 0 and the one before the last d+1 is < 1. Item 3 is the test. ∎ (given `spline_pieces`)

No line tests the distance of the knots of χ. None is needed: they are doubles, and this alone limits Dχ and D²χ (`node_ball`, conclusion 5).

**Used by.** `orbit/box.py:884` (`sweep`, for the stage defect from `defect/defect.py:464-471` and twice for `adjoint/second_model.py:170-174, 210-215`; the latter two give no χ), `defect/projected.py:464`, `adjoint/adjoint_defect.py:589`, `adjoint/norms.py:267`.

**Open.** Nothing.

## `CellGrid.at_cell` (lines 133-142)

It only sets fields, but `table`, `node_ball`, `weight_rule` and `weights` rest on what it sets.

**Assumes.**
- (i, j) is the number of a cell of the grid. *Callers: `orbit/box.py:888-889`, `adjoint/adjoint_defect.py:600`, `adjoint/norms.py:276` go through all cells of the grid, `defect/projected.py:480` through those that `cell_pieces` found with the breaks of this grid (:475 there); the later calls take the cells from there.*
- N is missing, or a pair (N₁, N₂) of whole numbers ≥ 1. *Callers: the numbers are those of the plan of the cell, or up to 3 larger. For the cell functions that call `weights`, the test :284-287 gives it: 2N₁−1 ≥ need_t ≥ 0 and 2N₂−1 ≥ need_x ≥ 0. (The needed lengths are ≥ 0, because the degrees n_t, n_x in a tuple are ≥ 0: by the formula under Computes of `slot_degrees`, page `orbit/defect_program.md`, for the slots, and `count_degree` and `join_degrees` form only sums and maxima of numbers ≥ 0 from them.) The only one that does not is `cell_suprema`; there N₁, N₂ ≥ 8 by conclusion 3 of `plan_suprema`, page `orbit/suprema.md`.*
- The slab is missing, or a pair (a, z) with 0 ≤ a < z ≤ N₁. *Caller: only `orbit/box.py:922` gives one; conclusion 8 of `sweep`, page `orbit/box.md`.*

**Concludes.** The output is the grid itself. Until the next call:
1. The grid stands at the cell (i, j) with the numbers of nodes N.
2. If N is given, the slab (a, z) is the given one, or (0, N₁) if none is given. So 0 ≤ a < z ≤ N₁, and nt = z−a ≥ 1. Without N the slab is (0, 0); such a call serves only for planning, where no slab is read.
3. `at_ends` = (i is the first radial cell, i is the last one). Both are never true together, because there are at least two radial cells (`CellGrid.__init__`, conclusion 1).
4. nw = `weight_degree_inner`, and twice this number in the last radial cell. It depends on i alone. So planning, dry run and evaluation of one cell have the same nw.

The stores of the grid are not changed.

**Computes.** Whole numbers only.

**Why.** Read off. A slab that begins with 0 also counts as given: Python treats only an empty pair as missing. ∎

**Used by.** `orbit/box.py:888, 906, 922, 938`; `defect/projected.py:480, 483, 503, 591`; `adjoint/adjoint_defect.py:600, 610, 617, 636, 644`; `adjoint/norms.py:276, 290, 313`. `defect/projected.py:504-505` also reads nw.

**Open.** Nothing.

## `CellGrid.job` (lines 152-159)

Exact. It gets a function f and its argument. In the dry run it notes the pair (f, argument) without a value and returns nothing. Afterwards it returns the value that is stored under this pair. If there is none, it computes f(argument), stores it under this pair and returns it. So outside the dry run **the returned value is f(argument)**, given the section `fill` for the values that `fill` has stored. *Assumption:* two arguments that Python calls equal describe the same table. They are tuples of whole numbers, doubles, texts and tuples of these, so this holds. **Used by.** `table` (:183), `node_ball` (:241), `weights` (:289, :293), `orbit/defect_program.py:394`. `defect/ranges.py:340-342` reads the store directly. **Open.** Nothing.

## `CellGrid.fill` (lines 161-171)

It calculates nothing itself, but all tables and weights rest on the property that each result is stored under its own argument.

**Assumes.**
- The noted functions are `basis_table_on_cell`, `radial_weights_on_cell`, `angular_weights_on_cell` and `radial_node_values`. *Callers of `job`, see there.* The value depends only on the argument and on fixed numbers of `orbit/tables.py` and `orbit/bases.py`, so it is the same in a helper process. *By reading: each sets the precision itself; the stores there keep only values that depend on their key.*
- `map` of a pool gives the results in the order of the arguments, and arrays of doubles come back from the helper process bit for bit. *`Audit/Common/Assumptions.md`, section 8, P5: documents for the order, sources (Python 3.13.5, NumPy 2.5.5) for the arrays ([places](../Common/Sources.md#p5)).*
- An error in a helper process is raised again here. *`Audit/Common/Assumptions.md`, section 8, N18: source of Python 3.13.5 ([places](../Common/Sources.md#n18)).*

**Concludes.** Nothing is returned. If the call returns:
1. For every pair (f, argument) that was noted, the store `jobs` holds f(argument) under this pair.
2. The dry run is over: `dry` is false, and no line sets it to true again.

If a table cannot be computed, the call ends with an error, and the dry run is not over.

**Computes.** The noted values that are missing, one function after the other: `radial_node_values` in this process, the others in the pool.

**Why.** The list of pairs without a value is made first and is not changed afterwards. For one function f, `args` holds the arguments of its pairs in some order. The results come in the same order (second assumption; for the values computed in this process Python's own `map` does it). The k-th result is stored under (f, k-th argument), so it is f of this argument. Each pair belongs to exactly one f, so after the loop each has its value. ∎ (given the second and the third assumption)

No test in this file would see two tables of the same shape that were exchanged. The certified run uses the order of `map` (P5) for every table of basis functions and every weight that was noted; the values of `radial_node_values`, and tables that are asked for only later, are made in this process. For errors (N18): `MapResult._set` keeps the first error, and `get`, which `map` calls, raises it; the documents show this only in an example. If an error were lost, the list of results would not be complete, and what stands in `jobs` would not be known.

**Used by.** `orbit/box.py:909`, `adjoint/norms.py:291`, `adjoint/adjoint_defect.py:618`, `defect/projected.py:484`; each after the dry run of all its cells.

**Open.** Nothing.

## `CellGrid.table` (lines 173-206)

**Assumes.**
- The grid stands at a cell (i, j) with N = (N₁, N₂) nodes, and with a slab 0 ≤ a < z ≤ N₁ of radial nodes. *Caller: `at_cell`, called at `orbit/box.py:906, 922, 938`, `adjoint/adjoint_defect.py:610, 617, 636, 644`, `adjoint/norms.py:290, 313`, `defect/projected.py:483, 591`. Without a slab a = 0, z = N₁.*
- `basis_table_on_cell` gives an array of shape (3, 7 or 4, F, n): one triple (hi, lo, rad) for each order, each of the F functions of the cell in their order, and each node. With T the exact entry (list below): rad ≥ |T−hi−lo| + 2η and rad ≥ 2024η, if hi and lo are finite. *Contract of `basis_table_on_cell` (`orbit/tables.py:163-180`) with conclusion 1 of `arb_to_ball` (:66-72). The formula of the radius is the one of `ball_pair`, see the page `bounds/arb_tables.md`.*
- `orders` is a tuple of rows of this array, at least one. *Caller: `orbit/defect_program.py:371-372`.*
- Doubles are rounded to nearest, also very small ones. *Specification: IEEE 754.*

**Concludes.** In the dry run nothing is returned (None), unless the table is already stored; the work is only noted. Otherwise the output is a band table with the parts hi, lo, start, κ = 2⁻¹⁰⁴ (`orbit/polynomials.py:24`), eta, stop = F. Exact entries T, for the functions B of the cell:
- axis t, exponents (e₀, e₁), f = t^{e₀}(1−t)^{e₁}B(t): orders 0-3 are f, Df, D²f, D³f; orders 4, 5, 6 are (f+Df)/2, (Df+D²f)/2, f+Df/2.
- axis x, exponents (k₁, k₂), f = x^{k₁}(1−x²)^{k₂}B(x): orders 0-3 are f, f′, f″, f‴.

Let η₀ ≥ 0 be the smallest number with |T−hi−lo| ≤ κ|hi| + η₀ for all entries of the table. Let e* = 0 if |lo| ≤ u|hi| for all entries, and e* = η/2 otherwise. If a table is returned:
1. All hi are finite, |lo| ≤ RN(u|hi|). *Test in `ball_on_card`.*
2. eta is +∞, or RN(eta·(1+8u)) ≥ (1+2u)η₀ + e*. The left side is what `band_apply` hands to the card (`arith/balls.py:787`). If eta is +∞, the results of `band_apply` have a radius that is not finite and claim nothing.
3. All entries of `start` are 0, and stop = F. This is right, because the coefficient array of the caller begins with the first function of the cell (`orbit/defect_program.py:375-387`) and has F rows (`band_width`).
4. *Slab, axis t:* the returned table has only the nodes a, …, z−1, with κ and eta of the whole table. Items 1-3 hold for it too.

Changed: the stores `jobs` and `cache`. The key of the store holds the axis, the space, the exponents, the two ends of the cell, the number of nodes and the orders, so everything on which the table depends. The slab is not in the key; it is cut anew in each call.

The table object is stored before it is filled (:187-194). If the memory of the card ends exactly there, an object without data stays in the store. The stages adjoint and norms catch this failure and try the cell again (`adjoint/adjoint_defect.py:564-575`, used at :638, 646 and `adjoint/norms.py:315`). The next request then finds the object, and reading a missing part raises another kind of error, which is not caught. So the run stops; no wrong number comes out of this.

This function does not call the constructor of `BandTable`, so eta < 10¹⁰⁰ is not tested here, unlike for the tables in `bounds/arb_tables.py`. The tests on stop, κ and F < 4096 are made in `band_apply` (`arith/balls.py:772-773`).

**Computes.** For each entry
- y = RN(RN(κ|hi|)·(1−8u)): the part of the error that κ pays;
- z = the maximum over all entries of RN(rad−y) and 0;
- eta = RN(z·(1+8u)).

rad cannot be "not a number" here, since `ball_on_card` refuses it. rad = +∞ gives eta = +∞.

**Why.** Let all numbers be finite. For one entry let D = |T−hi−lo| − κ|hi| and X = rad−y. κ is a power of two, so y ≤ κ|hi| + η/2, and X ≥ D + (3/2)η. Let c be the left side in 2.
- *The entry with the largest D > 0:* then η₀ = D. If X < 2⁻¹⁰²², the subtraction is exact, c ≥ X, and 2uD ≤ η; so c ≥ D+(3/2)η ≥ (1+2u)η₀ + e*. If X ≥ 2⁻¹⁰²², c ≥ (1−u)³(1+8u)²X ≥ (1+8u)X, which is enough.
- *All D ≤ 0:* then η₀ = 0. If e* = η/2, some entry has |hi| < 2⁻⁹⁶⁹, so y ≤ 3η and X ≥ 2021η; hence c ≥ e*. ∎

**Used by.** `orbit/defect_program.py:371` (x) and :372 (t). The tables go to `band_apply` at :388 and :391.

**Open.** Nothing.

## `CellGrid.node_ball` (lines 208-249)

**Assumes.**
- The grid stands at a cell with N₁, N₂ nodes and a slab a, z, as for `table`.
- `gauss_nodes` gives intervals that contain the Gauss nodes; each Arb result contains the exact result; `arb_to_ball` and `balls_of_arbs` turn intervals into balls that enclose. *Contracts of `gauss_nodes`, `arb_to_ball` (`orbit/tables.py:85-91, 66-72`), conclusion 1, and `balls_of_arbs` (`orbit/polynomials.py:33-36`).* That the low words are small is not assumed; the tests in conclusion 1 below give it, with the spare 2η in the radius of `arb_to_ball`.
- `name` is one of x, q, r, K, K1, K2, Z0, c0, c1, c2, c3, bb. *Callers: `orbit/box.py:104`, `defect/projected.py:307` (x, q, r); `orbit/defect_program.py:404` with the symbols made at `orbit/defect_program.py:76-100`.* Another name stops the call.
- c0 to c3 are asked for only on a grid with χ. *Caller: `orbit/defect_program.py:91-95`, only for class 2.*
- r, K, K1, K2, Z0 are asked for only after the dry run; in the dry run the call would stop with an error. *Callers: they return before this line in a dry run (`orbit/defect_program.py:393`, `defect/projected.py:290`, `adjoint/adjoint_defect.py:341`, `adjoint/norms.py:197`, `adjoint/second_model.py:116`, `orbit/box.py:333, 696, 838, 1029, 1116, 1137`, `orbit/suprema.py:173`).*
- For bb: `kappa_bound` is at least |κ| for each κ that the caller means, and a stored ball for bb was made with the present `kappa_bound`. *Callers: `orbit/box.py:885` with the number from `defect/defect.py:399-402`, which is not below the exact bound; `adjoint/adjoint_defect.py:596` and `adjoint/norms.py:273`, a double times 1+10⁻⁹. For a bound that is not 0 but below 2⁻¹⁰²¹ these two pages conclude `kappa_bound` ≥ |κ| only up to η, and carry this loss. The value is changed later only at `adjoint/norms.py:186, 190`, and `forget_kappa_ball` is called each time directly after (:187, 191), before anything else is asked. The way back (:189-191) is also taken if the work between fails, for example for lack of memory.*

**Concludes.** One output, a real ball with three axes (radial node, polar node, 1):

| name | shape | number enclosed |
|---|---|---|
| x, q | (1, N₂, 1) | x_j, and 1−x_j², at the Gauss nodes of the x cell |
| r, K, K1, K2, Z0 | (z−a, 1, 1) | the functions of `radial_node_values` at the nodes t_i, a ≤ i < z |
| c0, c1, c2, c3 | (z−a, 1, 1) | χ, Dχ, D²χ, 1−χ at the same nodes |
| bb | (1, 1, 1) | each κ with \|κ\| ≤ `kappa_bound` |

1. All h are finite, the low words are small, r ≥ 0 or +∞. *Tests: `ball_on_card`, and `arith/balls.py:278-283` through `balls_of_arbs`.* So |h−v| ≤ u|h| + η/2 + r for the enclosed number v.
2. The nodes are the same as those of `table` and `weights`, because all three call `gauss_nodes` with the same cell and the same number of nodes.
3. *High word alone.* If r ≤ 2⁻⁶⁰|v| and |h| ≥ 2⁻⁹⁶⁹, then |h−v| ≤ 1.01u|v|; and for 0 < v ≤ 1 then also 0 < h ≤ 1. In the same way r ≤ 2u|v| gives |h−v| ≤ 3.1u|v|. That r is so small: *specification, L4; a count in the source of FLINT 3.6.0 gives r < 2⁻²⁶²|v|.* Who needs how much stands under *Why*.
4. bb has the middle 0. The program can read another middle from a field `kappa_centre`, but no line of it sets this field. A negative `kappa_bound` or "not a number" stops in `ball_on_card`.
5. *Sizes.* With d the degree of χ, the exact numbers satisfy |Dχ| ≤ d·2⁵³ and |D²χ| ≤ 2d²·2¹⁰⁶ on [0, 1], for each χ that passes the tests :107-124. (The page `adjoint/adjoint_defect.md`, `cell_bounds`, uses the first. Nobody uses the second.)

Changed: the store `cache`. The key holds the name, the number of the cell and the number of nodes. It does **not** hold `kappa_bound`; therefore the assumption for bb.

**Computes.** In Arb with 300 bits: x_j and 1−x_j·x_j from the node intervals; the values of `radial_node_values`; for χ the exact polynomials p, t(1−t)p′, t(1−t)·(t(1−t)p′)′, 1−p of the cell, turned into Arb polynomials and evaluated at the node intervals. Then each interval becomes a triple of doubles. For bb the triple is (0, 0, `kappa_bound`), without rounding.

**Why.** Each step encloses. D = t(1−t)d/dt gives the polynomials for Dχ and D²χ. Item 3: |h−v| ≤ |l|+r ≤ u|h|+2⁻⁶⁰|v|, which is below 1.01u|v|. If v ≤ 1 and h > 1, then h ≥ 1+2u, and |h−v| ≥ h−1 is at least 2u, more than 1.01u; so h ≤ 1.

*Item 5.* Let T_j be the knots, T_0 the first one, and N_{j,k} the B-splines of degree k; they are ≥ 0 with sum ≤ 1. Then χ′ = Σ_j c_j N_{j,d−1} over 1 ≤ j ≤ n−1, with n the number of coefficients and c_j = d(C_j−C_{j−1})/(T_{j+d}−T_j).
- *No quotient by 0.* 0 stands only at T_0, …, T_d, and 1 only at the last d+1 places T_n, …, T_{n+d}; an inner knot is repeated at most d−2 times (tests :110-123). So T_j < T_{j+d} for 1 ≤ j ≤ n−1, and T_j < T_{j+d−1} for 2 ≤ j ≤ n−1.
- *Distance.* Two doubles 0 ≤ a < b satisfy b−a ≥ ub. And |C_j−C_{j−1}| ≤ 1 by :120. So |c_j| ≤ d·2⁵³/T_{j+d}.
- *First derivative.* Where N_{j,d−1} ≠ 0, t ≤ T_{j+d}. So t|χ′| ≤ d·2⁵³, and Dχ = t(1−t)χ′. (In Lean: `SplineDerivative.spline_derivative_bound` and `SplineDerivative.spline_sum_derivative_bound` in `Audit/Common/SplineDerivative.lean`. They need knots that are doubles, the first ≥ 0 and the right end of the cell ≤ 1, coefficients in [0, 1] and d ≥ 1; neither the multiplicities nor the clamped ends.)
- *Second derivative.* Its coefficients are (d−1)(c_j−c_{j−1})/(T_{j+d−1}−T_j), 2 ≤ j ≤ n−1, with t ≤ T_{j+d−1} where the B-spline is not 0. So t²|χ″| ≤ (d−1)·2⁵³·2d·2⁵³. As D²χ = t(1−t)(1−2t)χ′ + t²(1−t)²χ″, |D²χ| ≤ d·2⁵³ + 2d(d−1)·2¹⁰⁶ ≤ 2d²·2¹⁰⁶. ∎

*The width of the node intervals (L4).* It is below 2⁻²⁶² of the number, by a count in the source of FLINT 3.6.0. Some callers use only the high words and drop low word and radius, and no line tests the radii. They need these relative errors of the high word:
- `adjoint/adjoint_defect.py:351`, x, q and R: 2u, and x, q not above 1. A radius up to 2⁻⁶⁰ of the number is enough. This is the narrowest place.
- `adjoint/norms.py:202`: 4u for x and q in `gradient_frame`, 10⁻¹⁰ for q and R in the factors (:210-211) and for R at :255.
- `defect/ranges.py:356`, R: 10⁻¹⁰.

`defect/ranges.py:242` limits only the sizes of R, 1/R and 1/q. The counted width is far below the need.

*No further limit for Dχ and D²χ is needed.* The stage adjoint needs only |Dχ| ≤ d·2⁵³, which is conclusion 5, and no limit for D²χ (page `adjoint/adjoint_defect.md`, `cell_bounds`, Why (m)). No page of another stage uses such a limit: in the stage defect the tables with test fields are formed only on rings of class 0 (`orbit/box.py:265, 658, 812, 1009`), where exact numbers stand in place of χ and its derivatives (`orbit/defect_program.py:91-95`); the grids of the second model and of the projected defect have no χ; for the stage norms see `norm_bounds`, page `adjoint/norms.md`.

**Used by.** `orbit/box.py:104` (`node_symbols`), `orbit/defect_program.py:404` (`evaluate_batch`), `defect/projected.py:307`.

**Open.** Nothing.

## `CellGrid.forget_kappa_ball` (lines 251-254)

Exact. It removes from the store `cache` every ball for bb, for all cells and all numbers of nodes, and nothing else. So the next request of `node_ball` for bb makes a new ball with the `kappa_bound` that is set then. *Reason:* `node_ball` stores under a key that begins with ("node", name) (:216), and the call removes exactly the keys that begin with ("node", "bb"). All other keys of the store begin with "loc" (:146), with "sf" (`orbit/suprema.py:74`), with the key of a table (:187), or with "node" and another name. **Used by.** `adjoint/norms.py:187, 191`, each time directly after `kappa_bound` was changed. **Open.** Nothing.

## `CellGrid.weight_rule` (lines 256-278)

**Assumes.**
- The grid stands at a cell (the number of nodes is not needed).
- `deg` is a tuple of whole numbers (n_t, p_t, p_s, p_d, n_x, p_y, p_v) that is *valid* for the integrand G: on this cell G = P(t, x)·t^{p_t}(1−t)^{p_s}·d(t)^{−p_d}·(1−x)^{p_y}(1+x)^{p_v}, with P a polynomial of degree ≤ n_t in t and ≤ n_x in x. *Callers: all of them, listed below. The tuples are made by `count_degree` and `join_degrees` (`orbit/polynomials.py:88-137`) from `slot_degrees` (`orbit/defect_program.py:239-265`). The sections of these three functions conclude that the tuples are valid.*

**Concludes.** Three outputs mt = (k_t, k_s, k_d), mx = (k_y, k_v), need = (need_t, need_x), or no result. Nothing is changed. If the call returns, all numbers in mt and mx are ≥ 0, and with
- om_t = t^{−k_t}(1−t)^{−k_s}d(t)^{−k_d} and om_x = (1−x)^{−k_y}(1+x)^{−k_v},

1. om_t and om_x are finite and > 0 on the closed cell;
2. G dμ = L₀³·om_t·om_x·Q dt dx with a polynomial Q;
3. need_t ≥ (degree of Q in t) + nw if mt ≠ 0, and ≥ the degree of Q in t if mt = 0; the same for need_x with mx. Here nw is the degree of the polynomial that later replaces om_t or om_x; `at_cell` sets it to `weight_degree_inner`, and to twice this number in the last radial cell.

*Test (:267-273):* p_d ≥ 0; no k_t > 0 in the first radial cell, no k_s > 0 in the last radial cell, no k_y > 0 in the last x cell. A failure stops the call.

**Computes.** Whole numbers only. dμ = R²dR dx = L₀³t²(1−t)⁻⁴ dt dx. So put P_t = p_t+2 and P_s = p_s−4. Then k_t = max(−P_t, 0), k_s = max(−P_s, 0), k_d = p_d, k_y = max(−p_y, 0), k_v = max(−p_v, 0);
need_t = n_t + max(P_t, 0) + max(P_s, 0) + (nw if one of k_t, k_s, k_d is not 0), need_x = n_x + max(p_y, 0) + max(p_v, 0) + (nw if one of k_y, k_v is not 0).

**In Lean** (`Audit/Common/DegreeCountOrbit.lean`): `weight_rule_holds` has conclusions 2 and 3 (with the polynomial of degree nw that replaces the weight already multiplied in). Conclusion 1 and the tests of :267-273 are by hand.

**Why.** t^{P_t} = t^{max(P_t,0)}·t^{−k_t}, and the same for the other powers; so Q = P·t^{max(P_t,0)}(1−t)^{max(P_s,0)}(1−x)^{max(p_y,0)}(1+x)^{max(p_v,0)}. This gives 2 and 3. For 1: t = 0 lies only in the first radial cell, t = 1 only in the last, x = 1 only in the last x cell; 1+x ≥ 1; and d(t) > 0 on [0, 1], since L₀, r_c > 0. ∎

**Used by.** `weights` (:282). For planning the number of nodes: `orbit/box.py:224, 826, 1100`, `orbit/suprema.py:160`, `orbit/torus.py:222`, `adjoint/adjoint_defect.py:325`, `adjoint/second_model.py:103`, `adjoint/norms.py:113`. `defect/projected.py:503` uses mt and mx. The planners need not be right, since `weights` tests the length again.

**Open.** Nothing.

## `CellGrid.weights` (lines 280-300)

**Assumes.**
- The grid stands at a cell with N₁, N₂ nodes and a slab a, z; `deg` is valid for the integrand G on this cell, as in `weight_rule`. *Callers: as there.*
- If `signed` = 0: G ≥ 0 on the cell. *Callers: `orbit/box.py:328, 688, 1024, 1114`, `orbit/suprema.py:171`, `defect/projected.py:282`, `adjoint/adjoint_defect.py:340`, `adjoint/second_model.py:113`, `adjoint/norms.py:196`; in all of them the integrand is a sum of squares, or a product of such sums, with factors ≥ 0. Their pages must say so.*
- `radial_weights_on_cell` and `angular_weights_on_cell` keep their contracts. In the notation of `weight_rule`, let ω_i, t_i be the Gauss weights and nodes in t. Let p_t be the polynomial of degree ≤ nw that interpolates om_t at Chebyshev points, and e_t ≥ 0 a number with |p_t−om_t| ≤ e_t on the cell; if mt = 0, p_t = 1 and e_t = 0. They must give triples as from `arb_to_ball` for
  - `signed` = 0: W_i = ω_i·L₀³t_i²(1−t_i)⁻⁴·(p_t(t_i)+e_t)/om_t(t_i), and the number 0;
  - `signed` = 1: W°_i, the same without e_t, and a double E_t ≥ e_t/min om_t, or one that is not finite;
  - in x the numbers V_j, V°_j, E_x with ω_j in place of ω_i·L₀³t_i²(1−t_i)⁻⁴.

  *Contracts of the two functions (`orbit/tables.py:213-284, 287-318`), conclusions 1 and 2, with `chebyshev_majorant` (:183-210).*
- E_t and E_x are each 0 or larger than 10⁻⁸⁶; so E_tE_x is 0 or ≥ 2⁻¹⁰²². *Conclusion 4 of the same two functions (the length of the interpolation is at most 32).* Used for E.
- The product of two balls on the card encloses the product. *Caller: `ball_mul` in `arith/kernels/balls.cuh:125-133`, called through `Ball.evaluate`; its condition "l is small" is conclusion 3 of `ball_on_card`.*

**Concludes.** Two outputs. **Dry run:** (None, 0.0); the two tables are noted, and the length of the rule is already tested. **Otherwise** a ball for each node, in one column with (z−a)·N₂ rows, in the order (i, j) ↦ (i−a)·N₂+j, and a double E. This is the order of the nodes in `node_symbols` (`orbit/box.py:97-104`) and in the results of `evaluate_batch`. Let ∫ be the integral over the cell with dμ. The sums below run over all nodes of the cell; with slabs, the caller adds the slabs.

1. *`signed` = 0.* The balls enclose the numbers W_i·V_j, which are > 0, and Σ_ij W_iV_j·G(t_i, x_j) ≥ ∫G. **This holds not only for the integrand whose tuple was given, but for every integrand G ≥ 0 on the cell for which G·t²(1−t)⁻⁴/(om_t·om_x) is a polynomial of degree ≤ 2N₁−1−nw in t and ≤ 2N₂−1−nw in x** (without "−nw" in t if mt = 0, in x if mx = 0; nw is the doubled number in the last radial cell). For `deg` enters only through mt, mx and the test in 3. `defect/projected.py` uses the same weights for |F|² and for |F−G|²; that the second one has these prefactors and degrees is shown on that page (`projected_defect`, Why, "The weights fit |F−G|²"). E is exactly 0. If om_t = om_x = 1, the sum equals the integral.
2. *`signed` = 1.* The balls enclose W°_i·V°_j; no sign is claimed for them. For each G with this tuple, of any sign, |Σ_ij W°_iV°_j·G(t_i, x_j) − ∫G| ≤ E·∫|G|. E ≥ 0; it can be +∞, and then the claim is empty. More exactly: there is one function e(t, x) on the cell with |e| ≤ E, the same for all G with the same mt, mx and nw whose needed lengths (`weight_rule`, need) are at most 2N₁−1 and 2N₂−1, such that Σ_ij W°_iV°_j·G(t_i, x_j) = ∫G·(1+e). So the claim also holds for complex G. (`orbit/box.py` uses this form.)
3. The rule is long enough: 2N₁−1 ≥ need_t and 2N₂−1 ≥ need_x. *Test :284-287, in each call, also in the dry run.*
4. E_t and E_x are finite and ≥ 0. *Test :298-299; "not a number" fails; not in the dry run.* No upper limit, for example E ≤ 1, is tested here. `defect/defect.py:190` tests E < 1/2 for one pass. How large E can become is a point of the callers (page of `defect/ranges.py`).

Changed: only the store `jobs`; its keys hold the cell, the number of nodes, the powers, L₀, r_c, nw and `signed`. The slab is not in the key and is cut after reading.

Nothing is cut off at R = ∞: the last radial cell ends at t = 1, and its integral is the one up to infinity.

**Computes.** The two tables; the product of the radial balls (rows a to z−1) and the angular balls on the card; E = RN(RN(RN(E_t+E_x) + RN(E_tE_x))·(1+8u)).

**Why.** Put Q as in `weight_rule`.
- *`signed` = 0.* Let G be as in 1, and Q = G·t²(1−t)⁻⁴/(om_t·om_x). Q ≥ 0 on the cell, and om ≤ p+e for both factors. So ∫G ≤ L₀³∫∫(p_t+e_t)(p_x+e_x)Q dt dx. The integrand is a polynomial of degree ≤ 2N₁−1 in t and ≤ 2N₂−1 in x, since p has degree ≤ nw, or p = 1. (For the given tuple this follows from `weight_rule`, 3, and the test in 3.) So the Gauss rule is exact for it, and the terms of this rule are W_iV_jG(t_i, x_j). Gauss weights are > 0 and p+e ≥ om > 0; so W_iV_j > 0.
- *`signed` = 1.* In the same way Σ W°V°G = L₀³∫∫p_tp_xQ. And |p_tp_x − om_t·om_x| ≤ (E_t+E_x+E_tE_x)·om_t·om_x. So e = p_tp_x/(om_t·om_x) − 1.
- *E.* If E_tE_x is 0 or ≥ 2⁻¹⁰²², then E ≥ (1−u)³(1+8u)(E_t+E_x+E_tE_x), which is enough. This is so in all calls with `signed` = 1: each of E_t, E_x is 0 or larger than 10⁻⁸⁶, because e ≥ 4·max(om)/(ρⁿ(ρ−1)) with ρ ≤ 400 (`orbit/tables.py:45, 198-207`) and n ≤ 32 (nw is 8 or 16 in `defect/defect.py:464-471`, doubled in the last radial cell). ∎ (given the page of `orbit/tables.py`)

*The products in Lean* (`Audit/Common/ProductRules.lean`). `ProductRules.upperRule_prod`: the product of two `UpperRule`s is an `UpperRule` for the product measure, for measurable G whose slices are admissible. `ProductRules.signedRule_prod`: the product of two `SignedRule`s is one with E₁+E₂+E₁E₂ and e = (1+e₁)(1+e₂)−1, for integrable G with admissible slices, if each family holds one function without zeros (this gives that e₁, e₂ are measurable). `ProductRules.signedRule_cells` applies this to the signed rules of the two tables. The rounding of E is not in these statements; `SignedCellRule.cell_signed`, below, joins it.

**In Lean.** `SignedCellRule.cell_signed` (`Audit/Common/SignedCellRule.lean`) joins the theorems of the two tables, `CellGrid.weights.contract` (with the rounding of E) and the product of two signed rules. If E is finite, the balls enclose the weights of a signed rule of the cell whose error is the double E. `cell_upper` is the same for `signed` = 0. Both assume for each column the test of `ball_on_card` and in addition a finite radius. The program does not test that the radius is finite; a ball with the radius +∞ claims nothing, so this makes no result wrong. `cell_signed` also assumes the length test.

**Used by.** With `signed` = 0: the nine places named above. With `signed` = 1: `orbit/box.py:329, 690, 836, 1025, 1135`. The second output is used only there. The callers in `adjoint/norms.py:205`, `adjoint/adjoint_defect.py:355` and `defect/projected.py:345` replace the ball (h, l, r) by h+|l|+r, rounded and enlarged by a factor; their pages show that the result is ≥ W_iV_j.

**Open.** Nothing.

## Other functions

| function | lines | |
|---|---|---|
| `CellGrid.locate` | 144-150 | glue: `locate_cell` for the present cell and one axis, stored under space, axis and cell |
