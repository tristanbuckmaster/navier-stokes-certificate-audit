# orbit/polynomials.py

Small exact tools for the files in `orbit/` and `adjoint/`: formal polynomials whose coefficients are ball formulas; the rules by which degrees of functions on a cell are counted; the cut-off χ as an exact polynomial on each cell; and the refinement of the mesh in t.
Only `balls_of_arbs` rounds. The counted degrees decide how many nodes the Gauss rules have.
Functions with the names `is_zero`, `join_degrees` and `count_degree` also exist in `bounds/traced_modes.py`. They are other functions; `bounds/cell_polynomials.py` uses those.

## Notation

- u = 2⁻⁵³. ":n" means line n of this file.
- t is in (0,1), s = 1−t, x in (0,1), d(t) = L₀²t² + r_c²s².
- (n_t, p_t, p_s, p_d, n_x, p_y, p_v) is a *valid tuple* for g on a cell if g = G(t,x)·t^{p_t}s^{p_s}d(t)^{−p_d}(1−x)^{p_y}(1+x)^{p_v} with a polynomial G of degree at most n_t in t and n_x in x. The powers may be negative. Every tuple is valid for g = 0. G may have complex coefficients.
- A *ball* (h, l, r) *encloses* z: as in `Common/Words.md`, section 2.
- The constant `TABLE_REL_ERR` (:24) is exactly 2⁻¹⁰⁴. It is used at `orbit/cell_grid.py:190, 192`.

## `balls_of_arbs` (lines 33-36)

**Assumes.**
- `values` is a list, not empty, of real intervals of the library Arb. *Caller: `orbit/cell_grid.py:221` (x or 1−x² at the Gauss nodes), `orbit/cell_grid.py:236-238` (χ, Dχ, D²χ or 1−χ at the nodes), `orbit/box.py:122-126` (weights of the torus sum). A Gauss rule has at least one node. For an empty list the call stops with an error.*
- `arb_to_ball` gives for an interval V three doubles (h, l, r) with |v−h−l| ≤ r for every v in V, if h, l and r are finite. *Contract of `arb_to_ball` (`orbit/tables.py:66-72`), conclusion 1.*

**Concludes.** One output, a real ball vector on the card with as many entries as the list. Entry i encloses every number of the i-th interval, so also the exact number for which the interval was calculated.
- h is finite, |l| ≤ RN(u|h|) and r ≥ 0. *Test in `Ball.from_data`, `arith/balls.py:278-283`; each comparison is false for "not a number", so such an entry stops the call.*
- r = +∞ passes the test. Such an entry claims nothing.
- For very small h the test allows an l that is slightly larger than u|h|. This is the second payment of `Common/Words.md`, section 2: it needs r ≥ D + 2η, with D the distance and η = 2⁻¹⁰⁷⁴. *Supplier: `arb_to_ball`, conclusion 1; the number 10⁻³²⁰ added at `orbit/tables.py:72` is 2024η.*

**Computes.** No operation of its own: the triples are written into one array of doubles and copied to the card.

**Why.** Entry i is the triple of value i. Doubles are stored in an array of doubles without change, and the copy changes nothing. The rest is the contract of `arb_to_ball`.

**Used by.** `orbit/cell_grid.py:221, 236`; `orbit/box.py:126`.

**Open.** Nothing.

## `BoxPolynomial.__add__` (lines 57-63)

Exact. A `BoxPolynomial` is a formal polynomial. A monomial is a sorted tuple of the names of its variables, with repetition; in this program −1 stands for κ and 0 for a coordinate q_i of the box. A coefficient is a ball formula or an exact number. A monomial that is not in the table has the coefficient exactly 0. The function returns the sum: for each monomial of one or the other summand, the formula "coefficient + coefficient", where a missing one is the exact 0. The other summand may also be a ball formula or a number; it then is the coefficient of the empty monomial. The same function serves for the reversed order. Sums that are the exact number 0 are left out. A ball that only happens to enclose 0 is kept, so "not in the table" always means "exactly 0", which is what the callers use.

*Assumptions.* The other summand is a `BoxPolynomial`, a ball formula or a number (*caller:* all uses below; for something else the formula would stop later with an error). The sum of ball formulas encloses the sum (*caller* `arith/balls.py:510-674`).

*Used by* the formulas at `orbit/defect_program.py:97-215`, `orbit/box.py:147-191, 961-993`, `orbit/torus.py:200-207`, `adjoint/adjoint_defect.py:45-125`. Nothing is open.

## `BoxPolynomial.__sub__` (lines 70-71)

Exact. P − Q as P + (−Q), with the sum above. The minus sign changes each coefficient formula to its negative; for a ball this is exact. Same assumptions and same users as the sum. Nothing is open.

## `BoxPolynomial.__rsub__` (lines 73-74)

Exact. Q − P for a Q that is a ball formula or a number, as (−P) + Q. Same assumptions and same users as the sum. Nothing is open.

## `BoxPolynomial.__mul__` (lines 76-83)

Exact. The product of two formal polynomials: for each pair of monomials the coefficients are multiplied, the names are put together and sorted, and equal results are added up. The variables commute with each other and with the coefficients, which is right because all of them are numbers. The same function serves for the reversed order. Products that are the exact 0 are left out. Assumptions as for the sum; also the names in one polynomial can be sorted together (*caller:* the names are the whole numbers −1 and 0). Used in the same formulas as the sum; in `orbit/defect_program.py:97-100, 112-123` the products with K+κχ give the powers of κ. Nothing is open.

## `join_degrees` (lines 88-103)

It computes with whole numbers only. Several contracts name it as supplier, so it is written like a contract function.

**Assumes.** Nothing about the size or sign of the numbers. The arguments are tuples of 7 whole numbers, or `None`, which stands for "no function yet". *Caller: tuples of `count_degree`, `slot_degrees` or of the table `orbit/defect_program.py:39-52`, and sums of such tuples.*

**Concludes.** One output, a tuple. If the first argument is valid for g₁ and the second for g₂, the output is valid for g₁, for g₂ and for g₁+g₂. With one argument `None` the output is the other one; with two it is `None`.

**Computes.** The powers are p_t = min, p_s = min, p_y = min, p_v = min and p_d = max of the two. Then n_t is the larger of the two numbers n_t(i) + (p_t(i)−p_t) + (p_s(i)−p_s) + 2(p_d−p_d(i)), and n_x is the larger of the two numbers n_x(i) + (p_y(i)−p_y) + (p_v(i)−p_v).

**In Lean** (`Audit/Common/DegreeCountOrbit.lean`): `join_holds` is the conclusion for the two tuples. The case `None` is the trivial one above.

**Why.** Write g_i with the common powers. Then G_i is multiplied by t and s to the powers p_t(i)−p_t ≥ 0 and p_s(i)−p_s ≥ 0, by d^{p_d−p_d(i)}, and by 1−x and 1+x to powers ≥ 0. These are polynomials, and d has degree 2. So the new G_i has at most the degrees above, and G₁+G₂ has at most the larger ones.

**Used by.** :121; `orbit/box.py:66, 214, 248, 254, 652, 814, 815, 1002, 1110, 1131`; `orbit/torus.py:192`; `adjoint/adjoint_defect.py:195`; `adjoint/second_model.py:91`.

**Open.** Nothing.

## `count_degree` (lines 109-137)

It computes with whole numbers only. A degree that is too small gives a Gauss rule that is not exact, and in some stages nothing would notice it (see `slot_degrees` on the page `orbit/defect_program.md`). So it is written like a contract function.

**Assumes.**
- `leaf` gives for each symbol of the formula a tuple that is valid for the function that the symbol stands for. *Caller: `orbit/defect_program.py:247-261`; `orbit/box.py:130-135` with the tuples of the slots; `orbit/suprema.py:158`; `orbit/torus.py:218`; `adjoint/adjoint_defect.py:285`; `adjoint/norms.py:93-94`.*
- For "r" and "q" this tuple has n_t = n_x = 0, and the function is a constant ≠ 0 times the powers in the tuple. *Caller: R = L₀t/s and q = (1−x)(1+x), `orbit/defect_program.py:41-42`; all functions `leaf` above take these two from there.*
- `seen` is empty at the first call, or it was filled with the same function `leaf`. *Caller: `orbit/defect_program.py:263`, `orbit/box.py:245, 641, 999` and `orbit/torus.py:217` make a new one for each `leaf`; `orbit/suprema.py:158`, `adjoint/adjoint_defect.py:288` and `adjoint/norms.py:97` give an empty one. At `orbit/box.py:246-248` the table behind `leaf` gets new entries between two calls. They belong to symbols that do not occur in the earlier formulas, so nothing that was remembered becomes wrong.*

**Concludes.** One output, a tuple that is valid for the formula as an exact function of (t,x) on the cell. It is also written into `seen`, with the formula itself. So the formula stays alive, and Python cannot give its identity to another one.

All operations are covered: a constant, sum, product, 1/R and 1/q, and seven operations that keep the tuple (minus, complex conjugate, real part, imaginary part, factor i, factor 2ⁿ, change to a complex number). For the inverse of anything else, and for every other operation, the call stops with an error (:130, :135).

**Computes.** Constant: all numbers 0. Sum: `join_degrees`. Product: the sum of the tuples. Inverse of R or q: the tuple with the opposite signs.

**In Lean** (`Audit/Common/DegreeCountOrbit.lean`): `count_holds`, for trees of constants, sums, products, the operations that keep the tuple (as one real-linear map) and reciprocals of a symbol with n_t = n_x = 0, on the open cell 0 < t < 1, −1 < x < 1. That the tuples of the symbols hold is its hypothesis. The model of the tree is not compared with the program by Lean.

**Why.** By induction over the formula. In a product the polynomials and the powers multiply. The factors t, s, d, 1−x, 1+x are real, so conjugate, real part and imaginary part only change the coefficients of G. For 1/R and 1/q the second assumption gives the claim.

**Used by.** `orbit/defect_program.py:264`; `orbit/box.py:246, 247, 248, 645, 1001, 1002`; `orbit/suprema.py:157`; `orbit/torus.py:218`; `adjoint/adjoint_defect.py:288`; `adjoint/norms.py:97`.

**Open.** Nothing.

## `spline_pieces` (lines 145-174)

Exact arithmetic with rational numbers. The input is a spline χ = Σ_j C_j·N_j, given by knots T_0 ≤ T_1 ≤ …, a degree d and coefficients C_j, all of them doubles that are taken with their exact values. N_j is the B-spline of degree d that lives between T_j and T_{j+d+1}. The output is a function; for an interval (a,b) inside one knot interval it returns the polynomial with rational coefficients that is equal to χ on (a,b). Its degree is at most d.

*Computed.* Let T_c < T_{c+1} be the knot interval that contains (a,b). Starting from the constant 1, the d+1 B-splines that are not 0 there are built up by N_{j,k} = ω_{j,k}N_{j,k−1} + (1−ω_{j+1,k})N_{j+1,k−1} with ω_{j,k} = (t−T_j)/(T_{j+k}−T_j), k = 1, …, d. Only the j with c−k+1 ≤ j ≤ c occur in a quotient. For these, T_{j+k}−T_j ≥ T_{c+1}−T_c > 0, so there is no division by 0, also for multiple knots. The result is Σ_j C_j·N_j over j = c−d, …, c.

*Assumptions.* The knots are sorted and lie d+1 times at 0 and at 1 (*test* `orbit/cell_grid.py:110-117`, before the only call). The number of coefficients is (number of knots) − (d+1) (*test* :153). The interval (a,b) lies in one knot interval (*test* `orbit/bases.py:71-83`; the knots are among the break points of the grid, `orbit/cell_grid.py:88-91`). An infinite value or "not a number" stops the call, since it is not a fraction.

*What the caller uses* (`orbit/cell_grid.py:123-125`, the only one): the polynomial is exact. So the comparison with the polynomials 0 and 1 decides exactly on which cells χ = 0 and χ = 1; the derivatives formed at `orbit/cell_grid.py:233-235` are exact; the degree is at most d. Nothing is open.

## `inner_knot_multiplicity` (lines 177-181)

Exact. It leaves out the first d+1 and the last d+1 knots and returns how often the most frequent of the remaining ones occurs; 0 if there are none. The comparison of doubles is exact. *Assumption:* the first d+1 knots are 0, the last d+1 are 1, and all others lie strictly between, so the remaining ones are exactly the inner knots (*test* `orbit/cell_grid.py:110-117`, just before the call). *Used by* `orbit/cell_grid.py:119`: if the result is at most d−2, a spline of degree d has two continuous derivatives at every inner knot. This is a known fact about B-splines. Nothing is open.

## `refine_breaks` (lines 184-197)

A proposal: the places of the new break points need not be exact, since every later step uses the points that are stored. Other pages use four of its properties, so they are stated here.

**Assumes.**
- `breaks` is a sorted list of different doubles 0 = b_0 < … < b_N = 1 with N ≥ 1. *Caller: `orbit/cell_grid.py:89-90`, a sorted set of the mesh points of all fields and of the knots of χ. That each mesh runs from 0 to 1 and increases: tests `data/read.py:143-149, 156`; knots: `orbit/cell_grid.py:110-117`. The two ends of the result are tested again at `orbit/cell_grid.py:95-100`.*
- `ratio` is 1.5 or 1.2. *Caller: `defect/defect.py:34-35, 466`; `adjoint/second_model.py:210-214`; 1.5 at `orbit/box.py:874` (default), `defect/projected.py:464`, `adjoint/adjoint_defect.py:589`, `adjoint/norms.py:267`.*
- For conclusions 2, 3 and 4: b_1 ≥ 10⁻³ and 1−b_{N−1} ≥ 10⁻⁵. *Data check: `defect/ranges.py:57`, called at `defect/ranges.py:298-303` for the meshes of centre, second model, tangents, forces and adjoints; `defect/ranges.py:170` for the common grid of the passes in `defect/defect.py`.* If the inner points of these meshes satisfy this, so do those of their union. *For the knots of χ: `checks/side_conditions.py:632-637` compares the first and the last inner knot with the common grid.* The pins and the potentials are not on this list. They occur only on the grid of `adjoint/adjoint_defect.py:587-589`. So for that grid conclusions 2 to 4 are not claimed; no page uses them there.
- For conclusions 2 to 4: the logarithm and the power of Python have a relative error below 10⁻³. *Specification: `Common/Assumptions.md`, section 8, L10 for the logarithm (≤ 5u; manual of the GNU C library), section 5 for the power.*

**Concludes.** One output, a list of doubles; the input is not changed.
1. It is sorted, has no number twice, and contains every b_i. So each new cell lies in one old cell.
2. The last old cell (b_{N−1}, 1) is not divided. The first point after 0 is b_1, or it is larger than 0.087. So it is still ≥ 10⁻³.
3. At most 45 points are added for `ratio` = 1.5, and at most 101 for 1.2.
4. *Distance of new points.* Let 0 < p < p′ < 1 be neighbours in the result, not both old, and R(t) = L₀t/(1−t). Then R(p′)/R(p) ≥ 1.2 for `ratio` = 1.5, and ≥ 1.09 for 1.2. There is one exception: p and p′ are new points of the two different kinds (see Computes) in one old cell. This needs an old cell wider than 0.19 for 1.5, and wider than 0.09 for 1.2.

*Not claimed:* a lower bound for the distance in the exception, and for two old points. The refinement does not move old points. If all meshes in t of a field have the same breaks a < b, then R(b)/R(a) ≥ 1.0099 for neighbours a > 0, b < 1. *Data check `defect/ranges.py:56-58`: b−a ≥ min(b(1−a), 1/4)/101, and a(1−b) is at most each of the two.* If the meshes differ, no line limits the distance of two breaks from different meshes. A small distance does no harm to an enclosure, because each cell is treated with its exact end points.

*One state file* (header with SHA-256 beginning f3711f5a): its three meshes in t have the same 91 breaks, the widest cell is 0.0357, so the exception cannot occur. A run of the two rules with `ratio` = 1.5 gave: 99 points, and neighbouring radii differ by at least 3.1 % of the larger one. This is what `ring_pieces` (page `defect/projected.md`) needs, which asks for 2.4u. That the certified run used this file is not shown here.

**Computes.** Each old cell (l, r) except the last one gets two kinds of new points. For the first kind 1−t is divided in equal ratios, with m = ⌈ln((1−l)/(1−r))/ln(ratio)⌉ steps. For the second kind, if l > 0, t is divided in equal ratios, with m′ = ⌈ln(r/l)/ln(ratio)⌉ steps.

**Why.** *1:* the result is a sorted set that contains the input. *2:* in the first cell l = 0, so only the first kind occurs. If m ≥ 2, one step is a factor larger than √ratio, so the first new point is larger than 1 − 1/√ratio ≥ 0.087.
*3:* the numbers m−1 and m′−1 are smaller than the two quotients of logarithms. Summed over all cells but the last, these give (ln(1/(1−b_{N−1})) + ln(b_{N−1}/b_1))/ln(ratio) ≤ (ln 10⁵ + ln 10³)/ln(ratio), which is 45.43 for 1.5 and 101.03 for 1.2.
*4:* let ρ be `ratio`. New points of a kind exist only if m ≥ 2. Then the held quotient of logarithms is > m−1, so one step of this kind is a factor ≥ ρ^{0.998(m−1)/m} ≥ ρ^{0.499}, in 1−t or in t. This is 1.224 for 1.5 and 1.095 for 1.2. The held points have relative errors of 10⁻³ or less in 1−t or in t; the last subtraction adds 10⁻¹¹, since 1−p ≥ 10⁻⁵. So for neighbours of one kind, the ends of the old cell included, the factor is still ≥ 1.2, or 1.09. And R(p′)/R(p) = (p′/p)·(1−p)/(1−p′) is at least each of the two factors. Neighbours that are not of one kind are one of each kind in one old cell (l, r). Then (1−l)/(1−r) and r/l are both ≥ ρ^{0.998}. Put w = r−l and c = ρ^{0.998}−1. So l ≤ w/c and 1−r ≤ w/c, and 1 = l+w+(1−r) ≤ w(1+2/c). This gives w ≥ 0.199 for 1.5 (c = 0.4987) and w ≥ 0.0907 for 1.2 (c = 0.1995). In the first old cell l = 0, and there is only one kind.

**Used by.** `orbit/cell_grid.py:89`. Conclusion 1 is used on every grid. Conclusion 2 is used for `defect/projected.py`, whose grid carries only the centre, and for `cell_suprema` in pass F (`orbit/suprema.py:68-125`). Conclusion 3 is used for the number of cells or t-intervals in `defect/projected.py`, in `adjoint/second_model.py`, in the passes of `defect/defect.py`, and on the grid of the stage `norms` (page `defect/defect.md`). The fields of that last grid are centre, tangents, second model, adjoints and forces (`adjoint/norms_stage.py:32-57`), so all of them are in the data check `defect/ranges.py:298-303`. Conclusion 4 is for `ring_pieces` in `defect/projected.py`.

**Open.** Nothing.

## Other functions

| function | lines | kind | remark |
|---|---|---|---|
| `is_zero` | 28-30 | glue | true only for the exact number 0, never for a ball |
| `_as_polynomial` | 39-43 | glue | a ball formula or a number as polynomial with the empty monomial; also called `BoxPolynomial.of` (:55) |
| `BoxPolynomial.__init__` | 52-53 | glue | leaves out coefficients that are the exact number 0 |
| `BoxPolynomial.__neg__` | 67-68 | part of `BoxPolynomial.__sub__` and `BoxPolynomial.__rsub__` | the negative of each coefficient |
| `_rational` | 140-142 | part of `spline_pieces` | the exact value of a double as a fraction |
| `spline_pieces.on_cell` | 157-172 | part of `spline_pieces` | the polynomial for one interval |
