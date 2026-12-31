# orbit/tables.py

All numbers that the rules of Gauss need on a cell are made here, in Arb with 300 bits: nodes, weights, values of the basis functions with derivatives, and weights into which a factor with a pole outside the cell is worked in. Each number leaves the file as three doubles (h, l, r) that enclose it.
The tables are asked for in `orbit/cell_grid.py` (`table`, `weights`, `node_ball`) and used on the card by all passes of the stages `defect`, `second_model`, `adjoint` and `norms`; `defect/projected.py` takes nodes and weights of the Gauss rule directly (`gauss_on_card`, `defect/projected.py:52-60`), and through the grid the upper weights (`defect/projected.py:282`), the tables of the basis functions (`defect/projected.py:285`) and the values at the nodes (`defect/projected.py:307`).
**Notation.** t = R/(L0+R), x = cos θ, s = 1−t, D = t(1−t)·d/dt, S₀ = L0²+r_c², d(t) = L0²t²+r_c²(1−t)². An *Arb ball* is an interval of Arb, a *triple* is (h, l, r); "encloses" is as in `Audit/Common/Words.md`, section 2. RN is rounding to nearest, u = 2⁻⁵³, η = 2⁻¹⁰⁷⁴. A line number without a file belongs to this file.
**Common supplier.** Every result of Arb contains the exact value, and a comparison is true only if it holds for all numbers of the balls (*specification: FLINT, a standing assumption*). So below "the exact number" is meant, and the balls carry all rounding up to `arb_to_ball`. The number of bits only makes the balls small. Most functions run in helper processes (`orbit/cell_grid.py:169`); an error there is raised again in the main process, so no result is lost without notice.

## `exact_arb` (lines 59-63)

Exact. For a double, a whole number or a fraction it returns an Arb ball that contains exactly this value. The value first becomes a fraction without rounding. For a finite double the ball has radius 0, since 53 digits and a power of two fit into 300 bits. *Assumption:* the value is finite. *In effect a test:* the conversion to a fraction raises an error for infinity and "not a number". *Callers:* this file :89, 90, 191, 192, 199, 225, 226, 228, 233, 276, 277, 317; `orbit/cell_grid.py:55`; `orbit/suprema.py:78, 79, 84, 94`; `orbit/torus.py:180`; `defect/defect.py:121, 122, 182, 212, 213, 231, 232, 240, 250, 251, 535`; `adjoint/adjoint_stage.py:136, 137`. They use only that the value is contained.

**Open.** Nothing.

## `arb_to_ball` (lines 66-72)

**Assumes.**
- v is an Arb ball that contains the number x that the caller means. *Callers: this file :179, 273, 282, 300, 313, 316 (sections below); `orbit/cell_grid.py:67`; `orbit/polynomials.py:35`; `orbit/torus.py:31`.*
- float() of an Arb number, if finite, has an error of at most 2u relative, or at most η. *Specification: `Audit/Common/Assumptions.md`, section 8, L3 (to nearest); source of python-flint 0.9.0 and documents of FLINT.* Conclusion 2 needs more: rounding to nearest.
- Products and sums of doubles of Python are rounded to nearest, with gradual underflow. *Specification: IEEE 754.*
- If h or l is infinite or NaN, the upper end of |v−h−l| as Arb computes it is not finite, and float() of it is not finite. So a finite r implies that h and l are finite. *Specification: `Audit/Common/Assumptions.md`, section 8, L3; source of FLINT 3.6.0; the steps stand on the page `bounds/arb_tables.md`, `ball_pair`.*

**Concludes.** One output, three doubles (h, l, r).
1. If h, l, r are finite, then for **every** number x of v: |x − h − l| + 2η ≤ r. Also r ≥ (1+4u)·|x − h − l|, r ≥ 2024η, and r is never negative. This holds whatever h and l are. The callers with very small numbers use the spare 2η and 2024η (`orbit/cell_grid.py:173-206`, `orbit/torus.py:28-35`). The factor 1+4u is used at `defect/projected.py:340-343` when h is negative, for 1−x² and for the weight, which is a product of two such balls (page `defect/projected.md`, `centre_harmonics`, Why, item 2).
2. If float() rounds to nearest, then |l| ≤ u|h|. *This is tested later in the program:* at `orbit/cell_grid.py:38` for the tables, weights and values at the nodes, and at `arith/balls.py:280` for `orbit/polynomials.py:36`. **It is not tested for the roots of unity, `orbit/torus.py:31`.** With 1 and 2 the triple encloses x. The test |l| ≤ RN(u|h|) alone is enough too, because r has the spare 2η (`Audit/Common/Words.md`, section 2, second payment).
3. If the middle of v is too large for a double, or v is infinite or "not a number", then h or r is not finite. The tests named in 2 refuse an h that is not finite and an r that is "not a number"; r = +∞ passes and claims nothing. For `orbit/torus.py:31` this cannot occur, since |x| ≤ 1.

**Computes.** m = the middle of v; h = RN(m); l = RN(middle of v−h); D = the upper end of |v−h−l|, exact in Arb; r = RN(RN(RN(D)·(1+8u)) + 2024η). The constant 10⁻³²⁰ in the source is the double 2024η.

**Why.** D ≥ |x−h−l| by Arb. If D ≥ 2⁻¹⁰²², then RN(D)(1+8u) rounded is at least (1−2u)(1+8u)(1−u)D ≥ (1+4u)D ≥ D+2η, and adding a number ≥ 0 does not lower it. If D is smaller, the first two steps lose at most 2η, and 2024η is added without error; so r ≥ D+2η ≥ (1+4u)D, since 4uD ≤ 2η. For 2: let 2^k ≤ |m| < 2^{k+1}; then |m−h| ≤ u2^k ≤ u|h|, and for |m| ≥ 2⁻¹⁰²¹ the number u2^k is a double, so RN does not pass it. For |m| < 2⁻¹⁰²¹ the doubles have the distance η, so |m−h| ≤ η/2 and l = 0. (The middle of v−h is m−h, since 300 bits hold it.) ∎

**Used by.** The callers named above.

**Open.** Nothing.

## `gauss_legendre_01` (lines 75-82)

Exact, in Arb. For N ≥ 1 it returns two lists of length N: Arb balls for the nodes y₁ < … < y_N and the weights c₁, …, c_N of the Gauss rule on [0,1]. **The exact numbers satisfy 0 < y_i < 1, c_i > 0, and Σc_i·p(y_i) = ∫₀¹p for every polynomial p of degree ≤ 2N−1.** They come from the rule on [−1,1] by y = (1+z)/2, c = w/2. *Assumptions:* N is a whole number ≥ 1 (*callers: :87 with the node numbers of a plan, which are at least 4 by `orbit/box.py:198-201` and `orbit/torus.py:223`, or at least 8 by `orbit/suprema.py:62`; for weights the test `orbit/cell_grid.py:284-287` demands 2N−1 ≥ 0 again; `orbit/suprema.py:42`, the same numbers; `defect/projected.py:55`, whose page has N ≥ 2*). The library function returns balls for the k-th zero, in decreasing order, and for its weight (*specification: FLINT, "Legendre polynomials"*). The order after the reversal is used only at `defect/ranges.py:361`, which takes the last node as the largest; for all other callers it is enough that node and weight with the same number belong together and that every zero occurs once. The lists are kept for later calls in the same process; no caller changes them. **Nothing is concluded about the radius of the balls.** Callers that hand the ball to `arb_to_ball` do not need it. `gauss_on_card`, `defect/projected.py:52-60`, drops the radius and needs it below 2⁻⁶⁰. The balls are narrow enough. *Specification: `Assumptions.md`, section 8, L4; a count in the source of FLINT 3.6.0 gives radii below 2⁻²⁸⁹ of the number for 2 ≤ N ≤ 200.*

**Open.** Nothing.

## `gauss_nodes` (lines 85-91)

Exact, in Arb. It returns balls for the nodes a+(b−a)y_i and the weights (b−a)c_i of the Gauss rule on [a,b]. b−a is formed exactly as a fraction. **The exact nodes lie strictly between a and b, the weights are > 0, and the rule is exact for degree ≤ 2N−1.** *Assumptions:* a < b are finite doubles (*test `orbit/cell_grid.py:95-100`; the breaks are a sorted set, so neighbours differ; `defect/ranges.py:361` has 0 and 1*); N ≥ 1 as above. *Callers:* this file :169, 224, 292; `orbit/cell_grid.py:54, 220, 237`; `orbit/suprema.py:89`; `defect/ranges.py:361`. For equal arguments the result is the same, so tables, weights and values at the nodes belong to the same nodes. The balls, not only the exact nodes, are used in divisions by 1−t on the last cell; if a ball were so wide that it contained 1, the result would be infinite or "not a number", and the tests named at `arb_to_ball` refuse it. Nothing is concluded about the radius. Those who use only the middle or the high word need narrow balls: `defect/ranges.py:361`, the last node, and through `orbit/cell_grid.py:54` and `:220` the places `defect/ranges.py:356`, `adjoint/norms.py:202` and `adjoint/adjoint_defect.py:351`. For rules of at most 200 nodes the radii are below 2⁻²⁶² of the number. *Specification: `Assumptions.md`, section 8, L4.*

**Open.** Nothing.

## `basis_table_on_cell` (lines 163-180)

It is exact up to the last step. `orbit/cell_grid.py` and `orbit/defect_program.py` rest on it, so it is written like a contract.

**Assumes.**
- The argument is (axis, space, two exponents, a, b, N), axis "t" or "x", and [a,b] lies in one cell of the space. *Caller: `orbit/cell_grid.py:182-183` with a cell of the grid, whose breaks contain those of all fields. Test: `locate_cell` (:96) stops otherwise.* `defect/ranges.py:355` only reads the finished tables.
- The exponents are whole numbers ≥ 0. *Data checks: whole numbers `data/read.py:195`; the exponent of t and the two in x `data/read.py:385`; the exponent of 1−t `data/read.py:433` (it is even ≥ 1); for the potentials of the stage `adjoint` `data/read.py:629`. The changed exponents at `adjoint/adjoint_defect.py:191` are used for degrees only, not for tables.* A negative one would be harmless in t, where the nodes are inside (0,1).
- The space is a Hermite space or the constant function. *Test :97-100; any other space raises an error.*
- `hermite_values` and `constant_values` return balls for the F functions B of the cell and their first three derivatives, in the order of `orbit/bases.py`. *`orbit/bases.py:195-216`.*

**Concludes.** One output, an array of doubles with the axes (word h, l or r; row; function; node). Each triple has conclusions 1 and 3 of `arb_to_ball` for the exact number at the exact node:
- axis t, f = t^p(1−t)^q·B(t): seven rows f, Df, D²f, D³f, (f+Df)/2, (Df+D²f)/2, f+Df/2;
- axis x, f = x^p(1−x²)^q·B(x): four rows f, f′, f″, f‴.

The functions stand in the order of the space, the nodes in increasing order. The derivatives of B are taken with respect to t or x itself, not with respect to the variable of the unit cell. Whether h is finite and l is small is tested at `orbit/cell_grid.py:188`.

**Computes.** Let m = t^p s^q, λ = ps−qt, τ = ts, τ′ = 1−2t. In t:
- Dm = λm, D²m = (λ²−(p+q)τ)m, D³m = (λ³−3(p+q)λτ−(p+q)ττ′)m;
- DB = τB′, D²B = ττ′B′+τ²B″, D³B = (ττ′²−2τ²)B′+3τ²τ′B″+τ³B‴;
- the rows of f = mB by the rule for the derivative of a product.

In x the factor is multiplied out as a polynomial, differentiated three times, and combined with the derivatives of B by the same rule. Then `arb_to_ball` for each number.

**Why.** D is a derivation with Dt = τ, Dτ = ττ′, Dλ = −(p+q)τ, Dτ′ = −2τ. This gives all formulas for m and B by hand. (D applied to ττ′B′+τ²B″ gives (ττ′²−2τ²)B′ + (τ²τ′+2τ²τ′)B″ + τ³B‴.)

**Used by.** `orbit/cell_grid.py:183`, there through the helper processes (:169).

**Open.** Nothing.

## `chebyshev_majorant` (lines 183-210)

It receives two functions and assumes their contracts.

**Assumes.**
- a < b are finite doubles, n ≥ 1. *Callers :267, :310 with a cell of the grid and n = 8, 16 or 32: 8 or 16 by `defect/defect.py:39-41, 467`, `orbit/box.py:874`, `defect/projected.py:464`, `adjoint/second_model.py:157`, `adjoint/adjoint_stage.py:22, 113`, `adjoint/norms_stage.py:78`, and twice this in the last radial cell (`orbit/cell_grid.py:136`).* Every point lies in [a,b]. *The same calls, with the Gauss nodes.*
- f is analytic on a neighbourhood of [a,b], and `f` returns an Arb ball for f at each argument. *Callers: the functions `om` below.*
- Let μ and ℓ be the middle and the half length of [a,b]. For half axes A = ℓ(ρ+1/ρ)/2 and B = ℓ(ρ−1/ρ)/2, `majorant`(μ, A, B) returns None or a ball for a number M such that f is analytic on the closed ellipse with centre μ and these half axes, and |f| ≤ M there. *Callers: the functions `majorant` below.*

**Concludes.** Two outputs, or no result. Let p* be the exact polynomial of degree ≤ n that agrees with f at the n+1 points μ+ℓcos(kπ/n).
1. The list holds Arb balls for p*(z) at the given points z.
2. The second output is an exact number e ≥ 0 with **|p* − f| ≤ e on [a,b]**.
3. For some ρ of the list, e ≥ 4·max_{[a,b]}|f| / (ρⁿ(ρ−1)), and ρ ≤ 400. So e is not very small. The page of `orbit/cell_grid.py` uses this.
4. If no ellipse of the list can be used, an error stops the run (:208-209). If a bound is "not a number", it can only become the result, never hide a wrong finite value: a comparison with it is false. Then e is "not a number", and so are the weights; `orbit/cell_grid.py:35-41, 298` refuses them.

**Computes.** The 17 values ρ from 1.2 to 400 are the doubles themselves (:45). For each usable one: the upper end of 4M/(ρⁿ(ρ−1)). e is the smallest of them. The polynomial is found in exact form by Arb from the n+1 values.

**Why.** For f analytic and bounded by M in the ellipse, the interpolation polynomial at these points has an error of at most 4Mρ⁻ⁿ/(ρ−1) on the interval (a theorem of Bernstein's kind; Trefethen, *Approximation Theory and Approximation Practice*, Theorem 8.2, (8.3)). The choice of ρ is free: each usable one gives a true bound, so the list needs no assumption. For 3: [a,b] lies in the ellipse, so M ≥ |f| there.

**Used by.** :267, :310.

**Open.** Nothing.

## `radial_weights_on_cell` (lines 213-284)

**Notation.** om(t) = t^{−k_t}(1−t)^{−k_s}d(t)^{−k_d}. Let ω_i, t_i be the Gauss weights and nodes on [a,b], and p*, e the results of `chebyshev_majorant` for om; if all three exponents are 0, p* = 1 and e = 0.

**Assumes.**
- 0 ≤ a < b ≤ 1 doubles, N ≥ 1, exponents whole numbers ≥ 0, L0, r_c > 0, degree n ≥ 1. *Caller `orbit/cell_grid.py:289-292`: cells of the grid (test `orbit/cell_grid.py:95-100`); exponents as maxima with 0, and k_d ≥ 0 by the test `orbit/cell_grid.py:267-273`; L0, r_c by the data check `data/read.py:239`.*
- No pole of om on the cell: k_t = 0 or a > 0; k_s = 0 or b < 1. *Test :236-237, else an error. d has no zero for real t.*
- The constant `S_EXPONENT` is 0 (:42). Then every power of 1−t with this exponent is 1. *By reading; nobody changes it.* If the library gave "not a number" for the power 0⁰ at b = 1 (:280), the test `orbit/cell_grid.py:298` would stop the run.
- The exact numbers behind `gauss_legendre_01(N)` are a Gauss rule on [0,1]: nodes in (0,1), weights > 0, exact for degree ≤ 2N−1. *Contract of `gauss_legendre_01`, section above (FLINT, `legendre_p_root`, and the theorem of Gauss).*
- 1 ≤ n ≤ 32. *Callers: n is 8, 16 or 32, see `chebyshev_majorant`.*
- For each argument, Arb gives the exact polynomial and the exact numbers of `chebyshev_majorant` in balls, and the upper end of 4M/(ρⁿ(ρ−1)) is not below it. *The standing assumption on FLINT.* The bound |p*−om| ≤ e is **not** assumed: it is proved.
- An exact zero stays exact: 0 divided by a positive ball is 0, its upper end is 0 and float() of it is 0. Used for E = 0 when all exponents are 0. *Source of FLINT 3.6.0: `src/arb/div.c` (`arb_div` goes to `arb_div_arf` or `arb_div_wide`; both give midpoint 0 and radius 0 for an exact 0) and `src/arb/get_ubound_arf.c`; for float `Assumptions.md`, section 8, L3.*

**Concludes.** Two outputs. In both cases the first is an array with three rows (h, l, r) and N columns; each column has conclusions 1 and 3 of `arb_to_ball` for the exact weight.
1. *`signed` = 0.* The exact weights are W_i = ω_i·L0³t_i²(1−t_i)⁻⁴·(p*(t_i)+e)/om(t_i). **They are > 0, and Σ_i W_i G(t_i) ≥ ∫_a^b G·L0³t²(1−t)⁻⁴ dt for every G ≥ 0 on [a,b] for which G·t²(1−t)⁻⁴/om is a polynomial of degree ≤ 2N−1−n.** The second output is 0.
2. *`signed` ≠ 0* (only the value 1 is used: `orbit/box.py:329, 690, 836, 1025, 1135`). The weights are W°_i, the same without e. The second output E is a double with E ≥ e/min_{[a,b]} om, or not finite. So **|Σ_i W°_iG(t_i) − ∫G·L0³t²(1−t)⁻⁴dt| ≤ E·∫|G|·L0³t²(1−t)⁻⁴dt** for every G of this kind, with any sign. No sign is claimed for W°_i.
3. If all exponents are 0, both kinds agree, the rule is exact for degree ≤ 2N−1, and E = 0.
4. E is 0 or > 10⁻⁸⁶ for n ≤ 32. Whether it is small is not tested here; `orbit/cell_grid.py:298-299` tests that it is finite and ≥ 0.

The measure is R² dR, since R = L0·t/(1−t) and dR = L0(1−t)⁻²dt. On the last cell the integral goes up to R = ∞.

**Computes.** The exact numbers above, in Arb. The majorant of om on an ellipse with middle μ and half axes A, B is (μ−A)^{−k_t}·(1−μ−A)^{−k_s}·(S₀g²)^{−k_d}, with g² = ((|ζ₁−μ|−A)⁺)² + ((ζ₂−B)⁺)² and the zero ζ = ζ₁+iζ₂ = (r_c²+iL0r_c)/S₀ of d. It is None if a base with a positive exponent is not certainly > 0. The lower bound of om for E is b^{−k_t}(1−a)^{−k_s}·max(d(a), d(b))^{−k_d}. Then E = RN(float(upper end of e/this bound)·(1+8u)).

**Proved in Lean.** `orbit.tables.radial_weights_on_cell.contract` in `tables.lean`: conclusions 1 to 4. The majorant and the error of interpolation are the supporting theorem `sup_47`; the rules are proved there new. The integrals are over (a,b), and G ≥ 0 is asked only there. Conclusion 2 is stated in the stronger form Σ W°_iG(t_i) = ∫G(1+δ)·vol with one function |δ| ≤ E, for complex G.

**Why.** *Majorant.* For z in the ellipse |Re z−μ| ≤ A and |Im z| ≤ B. So |z| ≥ μ−A, |1−z| ≥ 1−μ−A, and z has a distance ≥ g from both zeros ζ and ζ̄ of d; d(z) = S₀(z−ζ)(z−ζ̄).
*1.* Put Q = G·L0³t²(1−t)⁻⁴/om ≥ 0. Then ∫Q·om ≤ ∫Q·(p*+e) = Σω_iQ(t_i)(p*(t_i)+e), by conclusion 2 of `chebyshev_majorant` and since the integrand has degree ≤ 2N−1. And p*+e ≥ om > 0.
*2.* The difference is ∫Q(p*−om), at most e∫|Q| ≤ (e/min om)·∫|Q|om. On [a,b]: t ≤ b, 1−t ≤ 1−a, and d is convex, so d ≤ max(d(a), d(b)).
*4.* Conclusion 3 of `chebyshev_majorant`: 4/(400³²·399) > 10⁻⁸⁶. So the last rounding of E loses at most u relatively, and 8u pays it and an error of 2u in float().

**Used by.** `orbit/cell_grid.py:289-292`. `defect/ranges.py:343, 353` reads the finished weights.

**Open.** Nothing.

## `angular_weights_on_cell` (lines 287-318)

**Notation.** om(x) = (1−x)^{−k_y}(1+x)^{−k_v}; ω_j, x_j are the Gauss weights and nodes on [a,b]; p*, e as before.

**Assumes.**
- 0 ≤ a < b ≤ 1 doubles, N ≥ 1, exponents whole numbers ≥ 0, n ≥ 1. *Caller `orbit/cell_grid.py:293`, as for the radial weights.*
- k_y = 0 or b < 1. *Test :293-294.* The factor 1+x has no zero for x ≥ 0.
- The Gauss rule on [0,1], 1 ≤ n ≤ 32, and Arb for the numbers of `chebyshev_majorant`: as for the radial weights, with the same suppliers.

**Concludes.** Two outputs, of the same kind as for the radial weights; there is no factor for the volume.
1. *`signed` = 0.* The exact weights are V_j = ω_j(p*(x_j)+e)/om(x_j) > 0. **Σ_j V_jG(x_j) ≥ ∫_a^b G dx for every G ≥ 0 for which G/om is a polynomial of degree ≤ 2N−1−n.** The second output is 0.
2. *`signed` ≠ 0.* The weights V°_j without e, and a double E ≥ e/min om, or not finite. **|Σ_j V°_jG(x_j) − ∫G dx| ≤ E·∫|G| dx**, with any sign of G.
3. If k_y = k_v = 0: the plain Gauss weights, exact for degree ≤ 2N−1, and 0.
4. E is 0 or > 10⁻⁸⁶ for n ≤ 32.

**Computes.** The majorant on an ellipse is (1−μ−A)^{−k_y}(1+μ−A)^{−k_v}. It is None if 1+μ−A, or for k_y > 0 also 1−μ−A, is not certainly > 0. E = RN(float(upper end of e(1−a)^{k_y}(1+b)^{k_v})·(1+8u)).

**Proved in Lean.** `orbit.tables.angular_weights_on_cell.contract` in `tables.lean`: conclusions 1 to 4, in the same form as for the radial weights.

**Why.** As for the radial weights, with Q = G/om. On [a,b] om ≥ (1−a)^{−k_y}(1+b)^{−k_v}.

**Used by.** `orbit/cell_grid.py:293`. `defect/ranges.py:343, 354` reads the finished weights.

**Open.** Nothing.

## Other functions

| function, lines | class | what it is |
|---|---|---|
| `table_pool` 51-56 | glue | starts eight helper processes once and returns them; `orbit/cell_grid.py:169`, `orbit/box.py:882`, `defect/projected_stage.py:68`, `adjoint/adjoint_stage.py:28`; ended at `driver/worker.py:438` |
| `_basis_values` 94-101 | part of `basis_table_on_cell` | values and derivatives of the functions of the cell; refuses other spaces |
| `_radial_rows` 104-143 | part of `basis_table_on_cell` | the seven rows at one node in t |
| `_angular_rows` 146-160 | part of `basis_table_on_cell` | the four rows at one node in x |
| `radial_weights_on_cell.s_power` 230-234 | part of `radial_weights_on_cell` | the power 0 of 1−t or 1−a, so 1 |
| `radial_weights_on_cell.om` 243-245 | part of `radial_weights_on_cell` | encloses om(t) |
| `radial_weights_on_cell.majorant` 247-261 | part of `radial_weights_on_cell` | the bound of om on an ellipse, or None |
| `angular_weights_on_cell.om` 296-297 | part of `angular_weights_on_cell` | encloses om(x) |
| `angular_weights_on_cell.majorant` 302-308 | part of `angular_weights_on_cell` | the bound of om on an ellipse, or None |
