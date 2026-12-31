# bounds/traced_modes.py

The second model Wˢ is a velocity field given by splines, one group of splines for each *mode* (j, n). This file gives, for one mode, (1) formulas for the velocity and its derivatives, (2) the numbers that enter the formulas at chosen points, (3) the degrees of the polynomials behind them. The results go only to `bounds/cell_polynomials.py`. It evaluates 24 amplitudes at Chebyshev points and makes from them polynomials on each cell.

**Notation.** t ∈ (0,1) and x = cos θ ∈ [0,1] are the variables, r = L₀t/(1−t) is the distance to the origin, q = 1−x², y = r²/(r²+r_c²), d(t) = L₀²t²+r_c²(1−t)². D = r·d/dr = t(1−t)·d/dt. K = β_c·y and Φ = (β_c/2)·log(1+r²/r_c²), so DΦ = K. A *scalar* is f = t^e₀(1−t)^e₁·x^kx·q^kq·Σ c_IJ B_I(t)C_J(x); in the field it is multiplied by exp(iwΦ), with an integer w, its *weight*.
An *expression* is a finite tree of named symbols, exact complex fractions and operations. Its *value* is what exact arithmetic gives when the symbols are replaced by numbers. That the card encloses this value is the task of `arith/balls.py`.
"Arb" is the interval library: its results contain the exact values (*specification: `Audit/Common/Assumptions.md`, section 5*). A failed test means that the call returns no result. Nothing in `bounds/` catches this.
"Encloses" and the kinds of supplier are as in `Audit/Common/Words.md`, sections 2 and 4. The letter η is used otherwise here: it is the constant in the error bound of a table.

## `BoxPoly.__add__` (lines 62-66)

A `BoxPoly` is a finite sum of monomials in named variables, with expressions as coefficients. The function returns the sum of two of them: for each monomial the sum of the two coefficients, a missing one counting as the exact number 0. A coefficient is dropped only if it is the exact fraction 0, so the value does not change. The function assumes that both arguments are expressions, exact numbers or a `BoxPoly`; the callers in this file give nothing else (:408-411, :422, :435, :459-479). In `bounds/` only the empty monomial occurs, because the symbols K, K1, K2 are entered with it (:396). So the object is a wrapper around one expression, and `cell_polynomials.py:46` takes out this one coefficient without losing another. The same function serves a sum with the `BoxPoly` on the right (:68).

## `BoxPoly.__mul__` (lines 79-85)

The product of two such sums: for each pair of terms the monomials are joined and sorted, the coefficients are multiplied, and equal monomials are added. The value is the product of the two values. Assumptions as for `BoxPoly.__add__`; the calls stand at :408-411, :435, :461-478, and at :100 for the weight times K. With the empty monomial on both sides the result has at most the empty monomial. An exact factor 0 gives the empty sum, whose value is 0. The same function serves a product with the `BoxPoly` on the right (:87).

## `join_degrees` (lines 103-114)

**What a degree tuple says.** The tuple (n_t, p_t, p_s, p_d, n_x, p_q, ε) *holds* for a function f on a cell if there f = t^p_t·(1−t)^p_s·d(t)^(−p_d)·q^p_q·P(t,x), with a complex polynomial P of degree ≤ n_t in t and ≤ n_x in x. A negative n_t or n_x means P = 0. p_q may be a half-integer, the other entries are integers. ε = 1 says that no factor exp(i·c·Φ) is left; in this file ε is always 1.

**Assumes.**
- The tuple a holds for f and the tuple b holds for g on the same cell. *Caller: `count_degree` (:130), the only one, by its own conclusion for the two summands.*
- p_q(a) − p_q(b) is an integer. *Test :107-109, made if the option `same_parity` is set. The only chain of calls sets it: `cell_polynomials.py:159`.* Halves are exact doubles, so the test is exact. No entry is "not a number": all come from integers and from the numbers ±1/2.

**Concludes.** One output, the returned tuple. It holds for f+g. Without the option `same_parity` this can be false; no call does that. If one argument is the empty value of Python, the other argument is returned; no call does that either, since `count_degree` always returns a tuple.

**Computes.** p_t, p_s, p_q are the minima and p_d is the maximum of the two entries. Then n_t is the larger of n_t(·) + (p_t(·)−p_t) + (p_s(·)−p_s) + 2(p_d−p_d(·)) over the two tuples, and n_x is the larger of n_x(·) + 2(p_q(·)−p_q). ε is the minimum. All in whole and half numbers, without rounding.

**Why.** Take t^p_t(1−t)^p_s d^(−p_d) q^p_q out of f. The rest is P times natural powers of t, 1−t, d and q; the power of q is natural by the second assumption. These factors have degree 1, 1, 2 in t and 2 in x. So the rest is a polynomial with the stated degrees. The same holds for g, and the two rests are added. ∎

**Used by.** `count_degree` (:130).

**Open.** Nothing.

## `count_degree` (lines 117-146)

**Assumes.**
- The function `leaf`, which is an argument, gives for each symbol of the expression a tuple that holds for the value of the symbol on the cell. *Caller: `cell_polynomials.py:159`. There `leaf` is the function returned by `leaf_degrees`, and for 1/r, q^(1/2), q^(−1/2) a table with (0,−1,1,0,0,0,1) and p_q = ±1/2 (`cell_polynomials.py:31-35, 154-155`). These three tuples hold: 1/r = (1−t)/(L₀t).*
- The memory `seen` contains only results for the same `leaf` and the same option. *Caller: a new one is made for each use, `cell_polynomials.py:156`.*
- Reciprocals are taken only of the symbols r and q. *Test :138-139.*
- Every other operation multiplies the value by a constant ≠ 0, conjugates it, or takes the real or imaginary part. *Test :142 against the list :41: minus, conjugate, real part, imaginary part, factor i, factor a power of two, "now complex". A stored array or any other operation is refused.*
- In a sum the powers of q differ by integers. *Test in `join_degrees`; the caller sets the option.*

**Concludes.** Outputs: the returned tuple, and new entries in `seen`. The tuple holds for the value of the expression on the cell. In `seen` each visited part of the tree stands with its tuple and with the part itself. So a part stays alive, and its address, which is the key, cannot be given to another part; :145 tests this once more. All branches are covered. The branch for reciprocals is not used by the present caller, because 1/r is a symbol of its own there.

**Computes.** By induction over the tree. Symbol: the tuple from `leaf`. Constant: (0,0,0,0,0,0,1). Sum: `join_degrees`. Product: the first six entries are added, ε is the minimum. Reciprocal of a symbol with n_t = p_d = n_x = 0: p_t, p_s, p_q change sign. All others: the tuple of the argument.

**Why.** Product: powers add, and degrees of polynomials add at most. Reciprocal: r and q are a constant times powers of t, 1−t, q, so the inverse is, too. Conjugate, real and imaginary part: the factors in front of P are real, and P gets other coefficients but no higher degree. Sum: `join_degrees`. ∎

**Used by.** `counted_degrees`, `cell_polynomials.py:159`. The degrees decide how many Chebyshev points are enough (`cell_polynomials.py:325`) and which coefficients are set to 0 (`:356-363`). A count that is too low would make the polynomial wrong. The test at `:359` would notice only what exceeds the error bound.

**Open.** Nothing.

## `leaf_degrees` (lines 149-174)

**Assumes.**
- The scalars of the tile are those of the expression. *Caller: `cell_polynomials.py:152` gives the tile that `amplitude_program` made together with the expressions (`:130-145`).*
- For a scalar f the stored numbers `degree` are at least the degrees of its basis functions in t and in x. *Caller: `bounds/second_model_state.py:51-57, 107`; a spline space with nl end conditions and parameter p has degree p+nl−2, a constant space 0.*
- The option `first` is set only if all points of the tile lie in the first radial cell, which begins at t = 0. *Caller: `cell_polynomials.py:145, 152`, from the property at `:99-102`; a tile that begins at t = 0 has one radial cell, `:292`.*
- The first v rows of coefficients of f are 0, with v = `vanishing_rows` ≤ nl. *Caller: `second_model_state.py:60-65, 86`.* The space begins at t = 0. *Test `data/read.py:125`, called at `second_model_state.py:55`.*
- In the first cell the basis function number I < nl vanishes at t = 0 to order I, and all later ones to order nl. *Caller: contract of `hermite_exact`, `orbit/bases.py:165-177`, with its exact test at `:144-162`.*
- If a cap (c_t, c_x) is given: on the cell in question every basis function in t that has a coefficient ≠ 0 there has degree ≤ c_t, and in x ≤ c_x. *Caller: `cell_polynomials.py:346`, with the degrees found by `active_cells` (`:223-252`) over all scalars of the mode. At `:317` the cap is (99, 99). It is above all degrees: the test `:268` with `:266-267` gives degrees ≤ 36.*

**Concludes.** One output, a function `leaf`. For the name of a symbol it returns a tuple that holds for the value of this symbol on each cell of the tile; with a cap, on the cell for which the cap was formed. The names covered are r, x, q, K, K1, K2 and the jets J(f, a, b), a, b ≤ 3, whose value is Dᵃ∂_xᵇ f without the factor exp(iwΦ). Another name stops the program. The argument `grid` is not used. n_t can be negative only if f is 0 on the cell; the tuple then holds with P = 0.

**Computes.** The fixed tuples (:32-39), without the last entry 1:

| name | value | n_t, p_t, p_s, p_d, n_x, p_q |
|---|---|---|
| x | x | 0, 0, 0, 0, 1, 0 |
| q | 1−x² | 0, 0, 0, 0, 0, 1 |
| r | L₀t/(1−t) | 0, 1, −1, 0, 0, 0 |
| K | β_c·L₀²t²/d | 0, 2, 0, 1, 0, 0 |
| K1 = DK | 2β_c·L₀²r_c²·t²(1−t)²/d² | 0, 2, 2, 2, 0, 0 |
| K2 = D²K | K1·2(r_c²(1−t)²−L₀²t²)/d | 2, 2, 2, 3, 0, 0 |

For J(f, a, b): let v be the number of vanishing rows if `first` is set, else 0. Let δ_t, δ_x be the degrees of f, cut to the cap if the space is not constant. Then n_t = δ_t−v+a, p_t = e₀+v, p_s = e₁, p_d = 0. If kq ≥ b, then n_x = δ_x+kx+b and p_q = kq−b. If kq < b, then n_x = max(δ_x+kx+2kq−b, 0) and p_q = 0.

**Why.** D(t^α(1−t)^γ P) = t^α(1−t)^γ·[(α(1−t)−γt)P + t(1−t)P′], so each D raises the degree by at most 1 and keeps the powers. ∂_x(q^k P) = q^(k−1)·(qP′−2kxP) raises it by at most 1 and lowers the power of q by 1. If kq < b, the function is a polynomial in x of degree ≤ δ_x+kx+2kq, and each derivative lowers it by 1. In the first cell only functions that vanish to order ≥ v at t = 0 are left, so the spline part is t^v times a polynomial of degree ≤ δ_t−v. ∎

**Used by.** `counted_degrees`, `cell_polynomials.py:152`.

**Open.** Nothing.

## `bspline_jets` (lines 181-211)

**Assumes.**
- d ≤ μ ≤ (number of knots)−d−2, the knots do not decrease, and k_μ < k_(μ+1). *Caller: `TileGrid.band` (:296), the only one. It passes on μ from `cell_spans`, whose test at :225 gives the first part; k_μ ≤ middle of the cell < k_(μ+1) is how μ is found (:224).*
- The knots are exact, and the Arb number t contains the exact point. *Caller: `TileGrid.band` (:293, :304, :333).*

**Concludes.** One output: four lists, for the derivatives of order 0 to 3, each with d+1 Arb numbers. Entry m of list o contains the o-th derivative at the exact point of the polynomial that equals the B-spline number μ−d+m of degree d on [k_μ, k_(μ+1)]. For o > d the entries are exactly 0. In the certified run only d = 0 occurs, for a direction in which the scalar is constant (`second_model_state.py:23, 51-57`). Then the lists are [1], [0], [0], [0]. The other degrees are covered by the text, but no data reach them.

**Computes.** The recursion of Cox and de Boor: with ρ = (t−k_j)/(k_(j+k)−k_j) the value of the B-spline j of degree k−1 goes with factor ρ to number j and with factor 1−ρ to number j−1 of degree k. For the derivative of order o: start with the values of degree d−o, and raise the degree o times; in the step to degree k the number k/(k_(j+k)−k_j) times the old entry j is added at j and subtracted at j−1. All steps in Arb, so rounding is contained in the result.

**Why.** *Indices and divisors.* In the step to degree k the program takes j = μ−k+1, …, μ. So j ≥ μ−d+1 ≥ 1, and j+k ≤ μ+d is at most the last number. As j ≤ μ and j+k ≥ μ+1, the exact divisor is at least k_(μ+1)−k_μ > 0. If the Arb number for the divisor contained 0, the quotient would have an infinite radius and still contain the exact value.

*Values.* On (k_μ, k_(μ+1)) let N_(j,k) be the polynomial of the B-spline j of degree k. By definition N_(μ,0) = 1 and N_(j,k) = ρ_j N_(j,k−1) + (1−ρ_(j+1)) N_(j+1,k−1), with ρ_j = (t−k_j)/(k_(j+k)−k_j) as above. So N_(j,k−1) enters number j with ρ_j and number j−1 with 1−ρ_j. The list of degree k has at place m the number μ−k+m; so number j = μ−k+1+m, at place m of the old list, enters the places m+1 and m of the new one, as in the program. Nothing is missing: N_(μ−k,k−1) and N_(μ+1,k−1) are 0 on the interval, since they live left of k_μ and right of k_(μ+1).

*One derivative.* Let p = Σ c_j N_(j,k) have the polar form P (`bounds/bernstein.md`, section `blossom`, steps 1 to 4, which hold for every degree k). Then c_j = P(k_(j+1), …, k_(j+k)). For fixed a ≠ b put P′(u₁, …, u_(k−1)) = k·(P(u₁, …, u_(k−1), b) − P(u₁, …, u_(k−1), a))/(b−a). As P is affine in the last argument, this does not depend on a and b. Since P is symmetric and affine, p′(t) = P′(t, …, t). So P′ is the polar form of p′, and by step 2 there the coefficients of p′ in degree k−1 are P′(k_(j+1), …, k_(j+k−1)). With a = k_j and b = k_(j+k) this is k(c_j − c_(j−1))/(k_(j+k)−k_j). For j = μ−k+1, …, μ this divisor is not 0, and the other N_(j,k−1) are 0 on the interval. Compare the factors of c_j on both sides (a term whose N is 0 on the interval counts as 0, also if its divisor is 0):
 N′_(j,k) = k·N_(j,k−1)/(k_(j+k)−k_j) − k·N_(j+1,k−1)/(k_(j+k+1)−k_(j+1)).

*Order o ≤ d.* Differentiate this formula s−1 times: the s-th derivatives in degree k come from the (s−1)-th derivatives in degree k−1 by the same rule. The old entry j is added at j and subtracted at j−1. The program starts with the values of degree d−o and does this o times, for k = d−o+1, …, d. The result is the list of o-th derivatives in degree d. For o > d the derivative of a polynomial of degree ≤ d is 0.

Every step is done in Arb with numbers that contain the exact ones, so the results contain the exact values. For d = 0 no step is done, and the lists are [1], [0], [0], [0]. ∎

**Used by.** `TileGrid.band` (:296).

**Open.** Nothing.

## `cell_spans` (lines 214-227)

**Assumes.**
- `breaks` are finite doubles that strictly increase. *Caller: `basis_table` (:281, :283) with the breaks of the grid, and `cell_polynomials.py:219`. In both cases they are sorted without repetition at `second_model_state.py:137` and `cell_polynomials.py:257`.*
- `cells` are numbers of cells of these breaks, not negative. *Caller: `basis_table` with the lists made at `cell_polynomials.py:85-86`; `cell_polynomials.py:219` with all cells.*
- The space is a spline space with nl end conditions and parameter p, or it is constant with the two knots (0, 1) or (−1, 1) and d = 0. *Caller: `second_model_state.py:51-57`; the reader makes no other spaces, `data/read.py:107-117`.*
- All breaks lie in the interval of the space. *Test `data/read.py:125-126`, called at `second_model_state.py:55`: every spline space begins at 0 (in t) or −1 (in x) and ends at 1. The two ends of a constant space are the same numbers.*

**Concludes.** One output, a list with one integer μ for each cell in `cells`: the number of the last of the d+1 basis functions that belong to this cell.
- *Spline space* (:216-219): d is the degree of the space, the cell lies inside one cell number k of the space, and μ = k(p−1)+d. A cell that is not inside one cell of the space stops the program in `cell_of` (`orbit/bases.py:86-97`).
- *Constant space* (:220-227): μ = 0, the only function.

Other B-spline spaces would pass through the second branch. They are not covered, and no call brings them. For them μ could be too large, namely if no double lies strictly between the two ends of the cell and the middle is rounded to the right end; then the knots at this end are counted, too.

**Computes.** In the second branch: every knot between the first and the last break must be a break (:223). For the cell [a, b] the middle is m = RN(a+b)/2, and μ = (number of knots ≤ m) − 1. Then d ≤ μ ≤ (number of knots)−d−2 is tested (:225).

**Why.** Constant space: the test at :225 reads 0 ≤ μ ≤ 0. So μ = 0 whenever the call returns, whatever the rounded middle was. Spline space: all comparisons in `cell_of` are between stored doubles and exact; the functions of cell k are number k(p−1) to k(p−1)+p+nl−2, and d = p+nl−2 is tested at :217. ∎

**Used by.** `TileGrid.basis_table` (:281, :283); `functions_on_cells`, `cell_polynomials.py:219`, only for constant spaces.

**Open.** Nothing.

## `TileGrid.__init__` (lines 237-265)

**Assumes.**
- `t_nodes`, `x_nodes` are Arb numbers that contain the exact points t_i ∈ (0,1), x_i ∈ (0,1). *Caller: `cell_polynomials.py:84`, the only one; the nodes are made at `:80-82` by `affine_node` and `chebyshev_zeros`.*
- `t_cell`, `x_cell` give for each point, in the same order, the number of its cell, and this number does not decrease. *Caller: `cell_polynomials.py:81-86`.*
- L₀, r_c, β_c are the doubles of the data file, and r_c > 0, L₀ > 0. *Caller: `cell_polynomials.py:283`, from `second_model_state.py:136-137`. Data check: 10 ≤ L₀ ≤ 100, 10 ≤ r_c ≤ 200, 0 < β_c ≤ 40 for this field, `defect/ranges.py:74-76` with `:298-303`. This is a later test (`Words.md`, section 4): it reads the numbers of the data file, not a result of this file, and `final` needs that stage (`driver/stages.py:76-80`).* An infinite value or "not a number" stops the program when it is changed into a fraction.
- `ball_vector` changes Arb numbers into balls on the card that enclose what they contained. *Caller: contract of `ball_vector`, `bounds/arb_tables.py:24-27`.* How `float` converts a number of Arb there (`ball_pair`, `bounds/arb_tables.py:20`): *specification*, `Assumptions.md`, section 8, L3.

The precision of 300 bits is not an assumption: with another precision the enclosures hold, only the radii are larger.

**Concludes.** No returned value. Fields set:
- `node_values`: six arrays of balls. Entry i of the array r, K, K1, K2 encloses r, K, DK, D²K at the exact point t_i, entry i of x, q encloses x_i and 1−x_i². All six belong to the same exact points. "Encloses" is meant in full, with a small low word (`ball_vector`, conclusion 2).
- `L0`, `rc`: the exact numbers, as Arb numbers. `t_breaks`, `x_breaks`: copies of the arguments as arrays of doubles. `n_t`, `n_x`, `t_nodes`, `x_nodes`, `t_cell`, `x_cell`: the arguments themselves.
- `_tables`: empty. The tile is not set yet; `set_tile` must come before any other use.

If Arb cannot bound a value, the radius is infinite and the ball claims nothing, or the middle is not a number and the test in `Ball.from_data` stops (`arith/balls.py:278-283`).

**Computes.** r = L₀t/(1−t), y = r²/(r²+r_c²), z = r_c²/(r²+r_c²). K = β_c·y, K1 = 2β_c·yz, K2 = 4β_c(z−y)yz. All in Arb.

**Why.** z = 1−y. Dr = r gives Dy = 2r²r_c²/(r²+r_c²)² = 2yz and Dz = −2yz. So DK = 2β_c·yz, and D²K = 2β_c(2yz·z − y·2yz) = 4β_c·yz(z−y). ∎

**Used by.** `ChebyshevGrid.__init__`, `cell_polynomials.py:84`. The arrays are read at `cell_polynomials.py:176`, L₀ and r_c at `:87` and `:112`.

**Open.** Nothing.

## `TileGrid.set_tile` (lines 267-274)

The function chooses the rectangle of cells for all later calls: radial cells c0 to c1−1, angular cells d0 to d1−1, counted from the first cell of the grid. It sets the slices of the points that belong to them (n_t points for each radial cell, n_x for each angular cell), their numbers, and it empties the memory `_tile_cache`. So no table and no answer of `is_active` from an earlier tile is used again. It assumes 0 ≤ c0 < c1 and 0 ≤ d0 < d1, with ends inside the grid, and that the points are stored cell by cell. *Caller: `ChebyshevGrid.set_cells`, `cell_polynomials.py:94-97`, called only at `:302` with bounds formed at `:300-301` from the active cells of the present rows; the order of the points is that of `:81-82`.* `coefficient_block`, `tile_table`, `is_active` and `cell_polynomials.py:121, 176, 186` use the result.

## `TileGrid.basis_table` (lines 276-286)

For an axis, a space, its degree d and two exponents e, the function returns a pair: the table made by `band` for all points of the grid, and for each point the number of the last basis function of its cell, from `cell_spans`. The pair is made once and kept in `_tables`. The key (axis, space, d, e) is complete, because the points, the breaks and the cells of the points do not change after the constructor; `cell_polynomials.py:91` only stores the same nodes again. Here `band` gets its assumption on the cells: the i-th number belongs to the cell of the i-th point. The working precision is set to 300 bits, which only keeps the radii small. *Callers: `table_rows` (:344), `tile_table` (:350); axis t with the exponents (e₀, e₁), axis x with (kx, kq).*

## `TileGrid.band` (lines 288-340)

**Assumes.**
- `last` gives for the i-th point the number μ_i of the last of the d+1 basis functions of its cell. *Caller: `basis_table` (:285), the only one, from `cell_spans`.*
- The points lie in their cells, inside (0,1), and the Arb numbers `t_nodes`, `x_nodes` contain them. *Caller: the constructor, see there.*
- The exponents are integers, and kx, kq ≥ 0. *Data check: integers `data/read.py:194-196`; not negative `data/field_guards.py:29`, called at `data/format.py:114`.*
- `hermite_values` gives Arb numbers that contain the values and the first three derivatives of the d+1 basis functions of the cell. *Caller: its contract, `orbit/bases.py:195-211`.* For a constant space: `bspline_jets`.
- `band_table` changes Arb numbers into a stored table with one common error bound. *Caller: its contract, `bounds/arb_tables.py:30-40`.*

**Concludes.** One output, a `BandTable` with stored numbers h + l, starts μ_i−d ≥ 0, and two constants κ = 2⁻¹⁰⁴ and η with 0 ≤ η < 10¹⁰⁰. For each order o, each k = 0..d and each point i, let X be the exact value named below for the basis function number μ_i−d+k at the exact point i. Then |X−(h+l)| ≤ κ|h|+η, h is finite, and l is tiny against h as tested in `arith/balls.py:278-283`. If such an η cannot be given, the constructor of the table stops (`arith/balls.py:739-741`).
The product on the card needs a little more, because `band_apply` hands on η·(1+2⁻⁵⁰), rounded (`arith/balls.py:787`). With u = 2⁻⁵³, let η₀ ≥ 0 be the smallest number with |X−(h+l)| ≤ κ|h|+η₀ for all entries, and let e* = 0 if |l| ≤ u|h| for all entries, otherwise e* = 2⁻¹⁰⁷⁵. Then RN(η·(1+2⁻⁵⁰)) ≥ (1+2u)η₀+e*. *This is conclusion 3 of `band_table`; the first inequality alone does not give it.*
- *Axis t*, F = t^e₀(1−t)^e₁·B(t), ten orders: number 0 to 3 is DᵒF; number 4 to 6 is (DᵒF+Dᵒ⁺¹F)/2 for o = 0, 1, 2; number 7 to 9 is DᵒF+Dᵒ⁺¹F/2.
- *Axis x*, G = x^kx·q^kq·C(x), four orders: ∂_xᵒG for o = 0 to 3.

The numbers 4 to 9 are never asked for: `cell_polynomials.py:183` takes only the orders of the symbols made at :391, which are 0 to 3. They can only enlarge η.

**Computes.** All in Arb, at the points, then `band_table`. Let ω = t^e₀(1−t)^e₁, c = −(e₀+e₁), σ = t(1−t), g₁ = e₀(1−t)−e₁t.
- g₂ = g₁²+cσ and g₃ = g₁³+3cσg₁+cσ(1−2t).
- DB = σB′, D²B = σ(1−2t)B′+σ²B″, D³B = (σ(1−2t)²−2σ²)B′+3σ²(1−2t)B″+σ³B‴.
- DᵒF = ω·Σ_i binom(o,i)·g_(o−i)·DⁱB, with g₀ = 1.
- ∂_xᵒG = Σ_i binom(o,i)·(x^kx(1−x²)^kq)^(o−i)·C^(i). The first factor is differentiated as a polynomial with whole coefficients.

**Why.** Dω = g₁ω and Dg₁ = cσ. If Dᵒω = g_o·ω, then g_(o+1) = Dg_o+g₁g_o. This gives g₂, and with Dσ = σ(1−2t) it gives g₃. The lines for DᵒB follow from D = σ·d/dt and σ′ = 1−2t. The rest is the product rule, and each step in Arb keeps the exact value inside. ∎

**Used by.** `basis_table` (:285).

**Open.** Nothing.

## `TileGrid.table_rows` (lines 342-345)

For an axis and a space the function returns the range of numbers from μ_first−d to μ_last, where μ_first and μ_last belong to the first and the last point of the present tile. This range contains every basis function that is not identically 0 on some cell of the tile. Reason: the breaks increase, so the numbers μ do not decrease along the points, and the functions of one cell are μ−d to μ. It assumes that a tile is set and not empty (*`set_tile`*) and that the points are ordered by cells (*caller `cell_polynomials.py:81-86`*). Users: `tile_table` (:352) and `coefficient_block` (:361-362).

## `TileGrid.tile_table` (lines 347-358)

**Assumes.**
- A tile is set. *Caller: `cell_polynomials.py:302` comes before `:303`, where `mode_on_box` leads to the two calls at `:180` and `:183`. There is no other call.*
- `rows` is a list of orders that exist in the table: 0 to 3. *Caller: `cell_polynomials.py:135-142` collects them from the symbols made at :391.*
- The full table has the properties under `TileGrid.band`. *Caller: `basis_table` (:350).*

**Concludes.** Outputs: the returned `BandTable`, which is also kept in `_tile_cache` until the next `set_tile`. Its order number a is the order `rows`[a] of the full table, its points are those of the tile, in the same order. The stored numbers are copies, and κ and η are those of the full table. So the error bound |X−(h+l)| ≤ κ|h|+η holds for each entry, and so does the inequality RN(η·(1+2⁻⁵⁰)) ≥ (1+2u)η₀+e* of `TileGrid.band`, with the η₀ and e* of the part. The second one is what `band_apply` assumes. The k-th entry of a point belongs to row (or column) start+k of the coefficients that `coefficient_block` names, with start ≥ 0, and the last one is inside this block.

**Computes.** The selected part of the full table, with starts μ_i−d−(μ_first−d). No rounding.

**Why.** η₀ and e* of a part are not larger than those of the full table, so the same κ and η serve for it. With m = μ_last−μ_first+d+1 rows in the block: 0 ≤ μ_i−μ_first and μ_i−μ_first+d+1 ≤ m, because the numbers μ do not decrease. The key of the memory has all arguments, and the tile is fixed until the memory is emptied. ∎

**Used by.** `node_amplitudes`, `cell_polynomials.py:180, 183`, for the two products with the coefficients.

**Open.** Nothing.

## `TileGrid.coefficient_block` (lines 360-362)

The function returns two ranges, the rows and the columns of the coefficient matrix of a scalar whose basis functions can be different from 0 on the present tile: `table_rows` for the space in t and for the space in x. All coefficients outside this block multiply functions that are 0 on every cell of the tile. The assumptions are those of `table_rows`. Users: `is_active` (:367), and `cell_polynomials.py:179`, which multiplies this block by the two parts made by `tile_table`; the first row of the block is the first function counted there. The kernel behind `band_apply` counts rows with 32 bits, so a block must have fewer than 2³¹ rows and columns. This holds: a space has (cells)·(p−1)+nl functions with p−1 ≤ 36 (`cell_polynomials.py:268`). In t there are at most 72 cells (*test* `cell_polynomials.py:419-421`), in x at most 5000, as each half width is at least 2·10⁻⁴ (*data check* `defect/ranges.py:60`).

## `TileGrid.is_active` (lines 364-369)

**Assumes.**
- The block of `coefficient_block` contains every coefficient that acts on the tile. *Caller: see there; a tile is set, `cell_polynomials.py:302`.*
- The matrix of the scalar has no stored entry equal to 0, and every coefficient ≠ 0 is stored. *Caller: `second_model_state.py:84-85` removes stored zeros.* `block_nonzero` asks whether the block has a stored entry (`second_model_state.py:38-39`), so "no" means that all coefficients of the block are 0. *Contract of `Scalar.block_nonzero` on the page of that file.* A coefficient that is not a number would count as ≠ 0; infinite ones and "not a number" are refused at `second_model_state.py:115`.

**Concludes.** Outputs: the returned truth value, kept in `_tile_cache` together with the scalar. So the address of the scalar, which is the key, stays valid. If the answer is False, the scalar and all its derivatives are exactly 0 on every cell of the tile. If it is True, nothing is claimed.

**Computes.** Whether the block of coefficients has an entry ≠ 0. No rounding, no threshold.

**Why.** On the tile the scalar is a sum over the block. If all coefficients of the block are 0, the sum is the zero function. ∎

**Used by.** `_jets` (:387), which then puts exact zeros in place of the symbols; `amplitude_program`, `cell_polynomials.py:128`. There all answers are part of the key under which a program is kept. So a program with exact zeros is used again only for tiles on which the same scalars are 0.

**Open.** Nothing.

## `_twisted` (lines 399-412)

The function takes the 4×4 table F_ab of a scalar (row a: a times D, column b: b times ∂_x) and three expressions κ, κ₁, κ₂. It returns the 4×4 table of exp(−iwΦ)·Dᵃ(exp(iwΦ)·F_0b), that is (D+iκ)ᵃF_0b, column by column:
row 0: F₀; row 1: F₁+iκF₀; row 2: F₂+2iκF₁+(iκ₁−κ²)F₀; row 3: F₃+3iκF₂+(3iκ₁−3κ²)F₁+(iκ₂−3κκ₁−iκ³)F₀.
Each row follows from the one before by D+iκ, if Dκ = κ₁ and Dκ₁ = κ₂. That κ = wK, κ₁ = wDK, κ₂ = wD²K is supplied by the only caller, `_summed_twisted` (:421), together with the meaning of the symbols K, K1, K2 in `TileGrid.__init__`. The factors 1, 2, 3, i, −1 are exact, and nothing is rounded: the result is a table of expressions. The factor exp(iwΦ) does not depend on x, so the columns are not mixed. For w = 0 the expressions κ are the exact 0 and the table is unchanged. `mode_components` uses all rows 0 to 3.

## `mode_components` (lines 441-480)

**Assumes.**
- `state.modes`[key] lists all scalars of the mode (j, n), each with its name, its exponents and its weight. *Caller: `amplitude_expressions`, `cell_polynomials.py:42`, the only one; the lists come from `read_second_model`, `second_model_state.py:68-137`, and are never empty.* For j₁ = j₂ or j₁+j₂ = 0 in the data (*keys* there) the list gives the right field only for x ≥ 0. This is enough, since all cells have x ≥ 0 (`cell_polynomials.py:257-263`, `:283`).
- For j = 0 only the names psi, omega, swirl occur, for j ≠ 0 only u_r and u_theta. *Test `second_model_state.py:106`. So no scalar of the velocity is passed over here.*
- Every scalar of the mode has the weight w = −n. *Test :420, for each scalar.*
- j·m ≠ 0 in the second branch. *j ≠ 0 by the branch :456; m is an integer ≥ 3, test `data/read.py:183`. It is kept as an exact fraction, `second_model_state.py:47`.*
- A scalar that is left out is exactly 0 on the tile. *Caller: `is_active`.*
- The symbols get the values r, x, q, K, DK, D²K, and J(f, a, b) = Dᵃ∂_xᵇf. *Caller: `node_amplitudes`, `cell_polynomials.py:174-185`, from `node_values` and from two products with `tile_table`.*

**Concludes.** Outputs: three 3×3 tables u, ut, wt of expressions, and new entries in `tile.scalars`, one for each scalar that is not left out, under the key that its symbols carry. No number is computed. Let U, V, C be the functions with
velocity of the mode = [U·e_r + sin θ·V·e_θ + sin θ·C·e_φ]·exp(i·j·m·φ), where U, V, C contain the factor exp(iwΦ).
Then the entry (a, b) of u, ut, wt, for a, b ≤ 2, has the value exp(−iwΦ)·Dᵃ∂_xᵇ of U, V, C. The caller uses a+b ≤ 2 (`cell_polynomials.py:46-47`). One name of a symbol means one function and has one type: r, x, q, K, K1, K2 are real, the jets are complex, and the name of a jet contains the address of its scalar, which stays valid because the state and `tile.scalars` keep the scalar. The compiled kernel needs this (`arith/balls.py:529`). If all scalars of a table are left out, its entries are the exact 0.

**Computes.** First, for each name, the sum of `_twisted` over its scalars (:415-424); a name that is missing gives zeros. Write ψ, ω, s, U, V for the fields of this name without the factor exp(iwΦ), s for the swirl. Without this factor D acts as D+iwK, and it is written D here:
- *j = 0:* U = −∂_x(qψ), V = −(Dψ+2ψ), C = rω+s. Here Dᵃ(rω) = r(D+1)ᵃω.
- *j ≠ 0:* U and V are the stored ones, and C = (i/(jm))·(DU+2U−∂_x(qV)).
- ∂_xᵇ(qF) = q∂_xᵇF−2bx∂_xᵇ⁻¹F−b(b−1)∂_xᵇ⁻²F, up to b = 3 (:427-438).

The number i/(jm) is an exact fraction; the card encloses it like any other constant.

**Why.** For j = 0 the stored scalars define the field by these formulas; `orbit/defect_program.py:134-154` has the same ones. For j ≠ 0 the stored scalars are U and V, and C is what zero divergence gives: r·div = DU+2U−∂_x(qV)+i·j·m·C. For j ≠ 0 this is 0 exactly for the C above. For j = 0 it is −(D+2)∂_x(qψ)+∂_x(q(D+2)ψ) = 0, as D commutes with ∂_x and with q. The derivatives need rows and columns up to 3, which `_twisted` and `_jets` give. ∎

**Used by.** `amplitude_expressions`, `cell_polynomials.py:42`, which forms velocity, its curl and the gradients of both.

**Open.** Nothing.

## Other functions

| function | lines | |
|---|---|---|
| `is_zero` | 44-45 | glue: is it the exact number 0? An expression with symbols is never called 0 |
| `BoxPoly.__init__` | 51-52 | glue: keeps the terms whose coefficient is not the exact 0 |
| `BoxPoly.of` | 55-60 | glue: wraps a number or an expression |
| `BoxPoly.__neg__` | 70-71 | part of `mode_components` (:460) |
| `BoxPoly.__sub__` | 73-74 | never called |
| `BoxPoly.__rsub__` | 76-77 | never called |
| `BoxPoly.__pow__` | 89-90 | part of `_twisted` (:411), only the power 3; a power below 1 would call itself until Python stops with an error |
| `BoxPoly.__getitem__` | 92-93 | glue: marks an expression as function of t or of x |
| `_WeightPoly.__rmul__` | 99-100 | part of `_summed_twisted`: weight times K, exact. The weight is a parameter of the compiled kernel, not part of its text |
| `count_degree.degree` | 121-122 | part of `count_degree` |
| `leaf_degrees.leaf` | 151-172 | part of `leaf_degrees`: the function that it returns |
| `exact_knots` | 177-178 | part of `TileGrid.band`: doubles to Arb without error |
| `_rational_ball` | 230-231 | part of `TileGrid.__init__`: a fraction to Arb |
| `TileGrid.band.basis` | 290-291 | part of `TileGrid.band`: spline space, cell number (μ−d)/(p−1), a whole number |
| `TileGrid.band.basis` | 295-296 | part of `TileGrid.band`: constant space |
| `symbol` | 372-374 | glue: a named symbol |
| `SymbolicTile.__init__` | 378-382 | glue: symbols r and x, empty list of scalars |
| `_jets` | 385-392 | part of `mode_components`: symbols J(f, a, b), or exact zeros if `is_active` says False |
| `_phase_symbols` | 395-396 | part of `mode_components`: symbols K, K1, K2 |
| `_summed_twisted` | 415-424 | part of `mode_components`: sum over the scalars of one name; tests the weight (:420) |
| `_times_q` | 427-438 | part of `mode_components`: product rule for 1−x² |
| `mode_components.twisted` | 452-453 | part of `mode_components` |
