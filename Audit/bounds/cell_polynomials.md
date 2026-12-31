# bounds/cell_polynomials.py

The second model Wˢ is a velocity field given by splines, a sum of *harmonics* (j, n). In one harmonic each component of the velocity (3), of its curl (3), of its gradient (9) and of the gradient of the curl (9) is a phase factor exp(i(μφ+wΦ)), μ = jm, w = −n, times an *amplitude* A(t,x). So there are 24 amplitudes, numbered 0 to 23. On each cell of a mesh this file writes A as a product of powers times a polynomial, and stores the polynomial with an error bound.
The results go to `bounds/second_model_suprema.py` (directly, `bounds/stage.py:54-72`) and through the store to `models/cell_models.py` (`models/stage.py:56-79`) and to two tests of the stored numbers (`checks/data_conditions.py:750-798` and `:1561-1583`, `checks/side_conditions.py:157-170`). A harmonic that is missing for a cell means there: it is 0 on this cell.

**Notation.** t, x, r, q, d, D, K, Φ and *scalar*, *expression*, *tile* are as on the page `bounds/traced_modes.md`; ρ, φ, z are cylinder coordinates, ρ = r·q^(1/2), z = rx. Cell (i,j) is [t_i, t_(i+1)] × [x_j, x_(j+1)], only with x ≥ 0; τ, ξ ∈ [−1,1] are its affine coordinates. N_t, N_x are the numbers of nodes in a cell. u = 2⁻⁵³, RN is rounding to nearest. "Encloses" is used as in `Audit/Common/Words.md`, section 2; the radius is called R here, because r is the distance. "Section 8, L1" and the like are entries of `Audit/Common/Assumptions.md`.
**An entry holds** for an amplitude A on a cell: its exponents (p_t, p_s, p_d, p_q), degrees (n_t, n_x), numbers C_ab, δ and ε are finite, and there are exact numbers c_ab with A = t^p_t (1−t)^p_s d^(−p_d) q^p_q · Σ c_ab T_a(τ)T_b(ξ) on the cell, |C_ab−c_ab| ≤ δ, C_ab = c_ab = 0 unless a ≤ n_t and b ≤ n_x, and Σ|C_ab−c_ab| ≤ ε. In the program δ is `err_coef` and ε is `err_sum`.
All work on the card runs on the current stream (`arith/balls.py:75-76`). A failed test ends the whole unit; nothing in `bounds/` catches it (`driver/worker.py:401` records the failure).

## `amplitude_expressions` (lines 40-60)

For one harmonic and a tile the function returns 24 items, in the order velocity, curl, gradient, gradient of the curl (matrices row after row; the row is the component, the column the direction; frame e_ρ, e_φ, e_z). Each item is an expression whose value at (t,x) is the amplitude, or the exact number 0. In both cases the amplitude on the tile is the value of the item. The exact 0 comes in two ways: all scalars that enter are left out because they are 0 on the whole tile, or the formula itself is 0, as ∂_φ v_z for j = 0. An exact number other than 0 cannot occur, because each amplitude is linear in the scalars; `amplitude_program` (:132) relies on this. The formulas, with u, û, ŵ the three components from `mode_components` (`bounds/traced_modes.py:441-480`):
- v_ρ = (ρ/r)(u+xû), v_φ = (ρ/r)ŵ, v_z = xu−qû;
- ∂_ρ(ρ^p f) = ρ^(p+1) r⁻² (Df−x∂_x f) + pρ^(p−1) f, ∂_z(ρ^p f) = ρ^p r⁻¹ (xDf+q∂_x f), and the direction φ gives (iμv_ρ−v_φ, iμv_φ+v_ρ, iμv_z)/ρ;
- curl v = (g_zφ−g_φz, g_ρz−g_zρ, g_φρ−g_ρφ), where g_ab is the derivative of component a in direction b.

These lines were compared with the source and with `bounds/cylinder_jets.py:29-103`. *Assumptions:* a tile is set, *caller* `amplitude_program` (:131); all scalars of the harmonic have the weight −n, *test* `bounds/traced_modes.py:420`; m is an exact number, *caller* `bounds/second_model_state.py:47`. At most three derivatives of a scalar occur. The source takes from each sum of monomials (`BoxPoly`) only the term with the empty monomial (:46). Nothing is lost: no other monomial occurs, because K, DK and D²K enter with the empty monomial and sums and products keep this (page `bounds/traced_modes.md`, `BoxPoly.__add__` and `BoxPoly.__mul__`). No rounding.

## `chebyshev_zeros` (lines 63-65)

For n ≥ 1 the function returns n Arb balls. Number i contains u_i = −cos((2i+1)π/(2n)), i = 0..n−1. The exact numbers increase and lie strictly between −1 and 1. *Assumptions:* n ≥ 1, *caller* `ChebyshevGrid.__init__` (:80) with N_t ≥ 17 and N_x ≥ 11 (`:266-267`). Arb contains the exact value (*standing assumption*); the 300 bits only make the balls small. A function of the same name in `bounds/second_model_suprema.py:190` is another one.

## `affine_node` (lines 68-71)

The function returns an Arb ball that contains (lo+hi)/2 + (hi−lo)/2·y for every y in the ball u. The ends lo, hi enter as exact doubles (`bounds/arb_tables.py:43-45`). *Assumptions:* lo and hi are finite, *caller* `ChebyshevGrid.__init__` (:81, :82) with the breaks of the mesh. If lo < hi and −1 < y < 1, the exact point lies strictly inside the cell.

## `ChebyshevGrid.__init__` (lines 78-92)

**Assumes.**
- `breaks_t` are finite and strictly increase from 0 to 1, `breaks_x` from −1 to 1, and 0 is one of `breaks_x`. *Caller: `rows_on_grid` (:283), the only one, from `cell_rows`; see its section.*
- The two pairs of numbers of cells are ranges first < end inside the mesh, and the angular cells have x ≥ 0. *Caller: the same line.*
- L₀, r_c, β_c are finite doubles, L₀, r_c > 0. *Data check: `defect/ranges.py:74-76` with 10 ≤ L₀ ≤ 100, 10 ≤ r_c ≤ 200, 0 < β_c ≤ 40, for this field by :298-303. That stage runs later; without it there is no finished result (`driver/stages.py:76-80`).*
- `ball_vector` turns Arb balls into balls on the card that enclose the same exact numbers. *Caller: contract of `ball_vector`, `bounds/arb_tables.py:24-27`.*
- `TileGrid.__init__` has its contract. *Caller: page `bounds/traced_modes.md`.*

**Concludes.** No returned value. Fields set, for all cells handed over:
- `t_nodes`, `x_nodes`: Arb balls that contain the exact nodes t = middle + half width·u_i of each radial cell, and the same in x. They are ordered cell by cell, increasing, N_t (N_x) in each cell, all strictly inside their cell. So 0 < t < 1 and 0 < x < 1.
- `t_cell`, `x_cell`: the number of the cell of each node. `origin`: the first radial and the first angular cell.
- `node_values`: balls that enclose at the exact nodes r, K, DK, D²K, x, q, and here also 1/r (`ri`), q^(1/2) (`Q`), q^(−1/2) (`iQ`).
- `L0`, `rc`, the breaks, N_t, N_x: the arguments. `_tables`, `_prefactors`: empty. No tile is set yet.

**Computes.** The three new functions are (1−t)/(L₀t), (1−x²)^(1/2) and 1/(1−x²)^(1/2), in Arb with 300 bits, then rounded to a ball with a high and a low word.

**Why.** 0 < t < 1 and 0 < x < 1, so all three are defined at the exact nodes. If Arb cannot bound a value, the middle is not finite and the test `arith/balls.py:278-283` stops, or the radius is infinite and nothing is claimed. ∎

**Used by.** `rows_on_grid` (:283).

**Open.** Nothing.

## `ChebyshevGrid.set_cells` (lines 94-97)

The function chooses the tile: radial cells c0 to c1−1 and angular cells d0 to d1−1, given with their numbers in the whole mesh. It subtracts `origin`, because the nodes are stored from this cell on, and calls `set_tile`, which also empties the memory for the old tile. It keeps the four numbers in `cells`, for `first_cell`. *Assumption:* the tile is not empty and lies in the grid, *caller* `rows_on_grid` (:302), the only one: the numbers come from the active cells of the present rows (:298-301).

## `ChebyshevGrid.first_cell` (lines 100-102)

The value is true exactly if the tile is the single radial cell number 0 and the mesh begins at t = 0. It is a property without arguments; it assumes that `set_cells` was called, *caller* `rows_on_grid` (:302, before :303). It is read at :127 (part of the key of a program) and :145. `leaf_degrees` and `counted_degrees` use: if it is true, all nodes of the tile lie in the cell that touches the origin; if it is false, no node does. The second needs that cell 0 is never put in a tile with others. `rows_on_grid` (:292) does this, as the mesh begins at 0.

## `ChebyshevGrid.prefactor` (lines 104-121)

**Assumes.**
- For the axis t the exponents are three integers with p_d ≥ 0; for the axis x it is one number p_q with 2p_q an integer. *Caller: `mode_on_box` (:326), the only one, from `counted_degrees`.*
- A tile is set, and the nodes are those of the constructor. *Caller: `rows_on_grid` (:302).*
- The middle of an Arb ball is changed into a double with relative error at most 2u. *Specification: section 8, L3 (the nearest double, so u); source of python-flint 0.9.0 and documents of FLINT.*

**Concludes.** Outputs: the returned array of doubles, one for each node of the tile on this axis, and a new item in `_prefactors`. Let G be the exact value t^p_t (1−t)^p_s d(t)^(−p_d), or q^p_q, at the exact node. If the returned number g lies in [2⁻⁵⁰⁰, 2⁵⁰⁰], then |g−G| ≤ 3.01u·G, and ≤ 2.01u·G if the conversion is to nearest. Outside this range nothing is claimed; `mode_on_box` tests the range (:327-329) in all rows and columns that it uses.

**Computes.** G in Arb with 300 bits, for all nodes of the grid; for the axis x as the power 2p_q of (1−x²)^(1/2). Test :117: radius ≤ 2⁻⁵³·|middle| for each node. Then g = the double made from the middle. The values are kept under the key (axis, exponents). The key is complete, because the nodes do not change.

**Why.** A comparison of Arb balls is true only if it holds for certain, so an infinite radius or "not a number" fails. The test gives |G−middle| ≤ u|middle|. With the conversion error 2u the sum is ≤ 3u(1+4u)·G. In the stated range g is far from the very small doubles. ∎

**Used by.** `mode_on_box` (:326, two calls).

**Open.** Nothing.

## `amplitude_program` (lines 124-146)

The function returns a record for the present tile and one harmonic: `expressions`, those items of `amplitude_expressions` that are not the exact 0; `index`, their numbers among the 24, increasing; `kernel`, the compiled kernel that evaluates them as complex balls; `scalars`, the list of scalars with the orders of D and ∂_x (0 to 3) in which they occur; `tile`; `first` = `first_cell`; and an empty memory `degrees`.
What `node_amplitudes` and `counted_degrees` use: (1) an amplitude that is not in `index` is exactly 0 on the tile; (2) the record belongs to the present tile, although records are kept in the state.
(2) holds because the formulas depend on the tile only through the answers of `is_active`, and the key has the harmonic, `first_cell` and all these answers in a fixed order. The state is made new in each unit (:398) and has one grid (:283). *Assumptions:* a tile is set, *caller* `rows_on_grid` (:302); `is_active` = False means "0 on the tile", *caller* its contract on page `bounds/traced_modes.md`. For the kernel: contract of `FusedKernel`, `arith/balls.py`. *Used by* `node_amplitudes` (:171).

## `counted_degrees` (lines 149-166)

**Assumes.**
- The record belongs to the present tile. *Caller: `mode_on_box` (:317, :346), from `node_amplitudes`.*
- `cap` = (c_t, c_x), and on the cell in question each basis function in t with a coefficient ≠ 0 has degree ≤ c_t, in x ≤ c_x. *Caller: `mode_on_box`. At :317 it is (99, 99), above all degrees, which are ≤ 36 by the test :268; so the result serves every cell of the tile. At :346 it is formed from the degrees of `active_cells` for the one cell, and at least 1; so the result serves this cell.*
- `leaf_degrees` and `count_degree` have their contracts. *Caller: page `bounds/traced_modes.md`.*
- With v the number of vanishing rows of a scalar: e₀+v ≥ 2 (`omega`: ≥ 1); only for the term ψ = x·h(t) of the harmonics with j = 0 it may be 1, and then e₀ = 1, v = 0. *Test while the data are read: `bounds/second_model_state.py:87-89`.*
- e₀, e₁ ≥ 0. *Data check: `data/field_guards.py:29`, called at `data/format.py:114`.*
- A spline space in t has 2 ≤ nl ≤ 3 and p ≥ nl+1. *Data check `data/field_guards.py:31-32`; test `data/read.py:124`.* It is used only for the sign of n_t.
- The expressions mean what the section `amplitude_expressions` says. *Caller: there, with `bounds/cylinder_jets.md`.*
- Only for the count in x: each scalar has degree ≤ 36 in x, and kx, kq ≤ 2. *Test :266-268, before the call; data check `defect/ranges.py:86`, for this field by :298-303.*

**Concludes.** Outputs: the returned list, also kept in `degrees` under the key `cap`. It has one item (n_t, p_t, p_s, p_d, n_x, p_q) for each amplitude in `index`, in this order. On each cell served, A = t^p_t (1−t)^p_s d^(−p_d) q^p_q·P with a polynomial P of degree ≤ n_t in t and ≤ n_x in x. p_t, p_s, p_d, n_t, n_x are integers, 2p_q is an integer, p_d ≥ 0, n_x ≥ 0. Also p_t ≥ −2, p_s ≥ −1, p_q ≥ −1 (used by `mode_on_box`). On the cell at the origin p_t ≥ 0.
n_t ≥ 0, with one exception: on the cell at the origin n_t can be −1 or −2 if P = 0 there and only scalars that are constant in the spline variable t act on the cell. In these cases every scalar in the amplitude has only coefficients 0 on the cell. What follows from this stands under `cell_entry`.
*The count in x* (used by `enclose`, page `models/cell_models.md`, items 4 and 5 (b) of its Why):
1. n_x + 2p_q ≤ 44 for the velocity, ≤ 45 for the curl and the gradient, ≤ 46 for the gradient of the curl.
2. 2p_q ≤ 6 for all 24 amplitudes; ≤ 5 for the curl and its gradient.
3. 2p_q is odd for the components ρ and φ of the velocity and of the curl, and even for z. In both gradients 2p_q is even for ρρ, ρφ, φρ, φφ, zz and odd for ρz, zρ, φz, zφ. So the components ab and ba have the same parity. (This is said of amplitudes in `index`. The others are 0, with the stored exponent 0.)

**Computes.** The rules of `count_degree`, with tuples for the three extra symbols (:31-35): 1/r = (1−t)/(L₀t) and q^(±1/2). Test :160: no phase factor is left. If `first` is set and p_t < 0, then (n_t, p_t) is replaced by (n_t+p_t, 0). All numbers are small integers or halves, without rounding.

**Why.** *The tuples hold.* The table is right for 1/r and q^(±1/2), and `leaf_degrees` for all other symbols. So by the contract of `count_degree` each tuple holds for the value of its expression on each cell served. All symbols have integers (p_q: integers or halves), p_d ≥ 0 and n_x ≥ 0; in a product the entries add, and in a sum p_d is the greater one and n_x is at least the greater one. No symbol has a phase factor, so the test :160 passes.

*The powers.* An amplitude is made as ρ^p·F (`bounds/cylinder_jets.md`), and at the end ρ = r·q^(1/2) is put in, |p| times. The number of factors r minus the number of factors 1/r, with ρ^p counted as p, is the same in all terms of the velocity: 0, and 1 for `omega` (C = rω+s). Each derivative lowers it by 1: ∂_ρ takes ρr⁻² or ρ⁻¹, ∂_z takes r⁻¹, the direction φ takes ρ⁻¹. The change of ρ² into r²q in a sum (`bounds/cylinder_jets.py:70-77`) leaves it. So a term of a derivative of order k ≤ 2 has the number σ−k, σ = 1 for `omega`, else 0. A factor r has (p_t, p_s) = (1, −1), and 1/r has (−1, 1). K, DK, D²K only add numbers ≥ 0. Hence p_t ≥ e₀+v+σ−k and p_s ≥ e₁−σ+k for each term, where v counts only if `first` is set. A sum takes the minimum. So p_t ≥ −2 and p_s ≥ −1. For p_q: all symbols except q^(−1/2) have p_q ≥ 0, and q^(−1/2) enters only at the end, |p| times if p < 0. The velocity has p = 1, 1, 0, a derivative lowers p by at most 1, and a sum takes the smaller p. So p ≥ −2 and p_q ≥ −1.

*The change at the origin.* Let `first` be set and p_t < 0. Say that f has order ≥ s if f = t^s·g near t = 0, with g smooth in t ≥ 0 and x, for x inside the cell; there 0 < x < 1. Orders add in products. D keeps the order, as D(t^s g) = t^s(1−t)(sg+t∂_t g), and so do ∂_x, x, q^(±1/2) and exp(iwΦ). The factor r raises it by 1, 1/r lowers it by 1. So ∂_ρ = q^(1/2)r⁻¹(D−x∂_x), ∂_z = r⁻¹(xD+q∂_x) and the division by ρ lower it by at most 1. A scalar has order ≥ e₀+v.
(1) *The amplitude is bounded for t → 0, x fixed.* If all scalars have order ≥ 2 (`omega`: ≥ 1), the formulas of `mode_components` give a velocity of order ≥ 2, and two derivatives leave order ≥ 0. The other case is j = 0 with a term ψ = x·h(t) of order 1. With its phase factor it is ψ = c·x·r + ψ₂, c a number, ψ₂ of order ≥ 2. The velocity is linear in ψ, and ψ₂ is covered. For c·x·r we have D r = r, so U = −∂_x(qψ) = cr(3x²−1), V = −(D+2)ψ = −3cxr, v_ρ = q^(1/2)(U+xV) = −cρ, v_φ = 0, v_z = xU−qV = 2crx = 2cz. This linear field has a constant gradient (−c, −c, 2c on the diagonal) and the curl 0. So all its amplitudes are bounded. The phase factor has modulus 1.
(2) *P is divisible.* For fixed x inside the cell all factors except t^p_t and P have a limit ≠ 0. So P(t,x) = O(t^(−p_t)), and the coefficients of t^i, i < −p_t, in P vanish at this x. They are polynomials in x and vanish at infinitely many points, so they are 0. Hence P = t^(−p_t)·P₁ with P₁ of degree ≤ n_t+p_t in t (P = 0 if this is negative), and (n_t+p_t, 0) is right.

*The sign of n_t.* Each amplitude is linear in the jets J(f, a, b), whose n_t is δ_t−v+a, with δ_t the degree of f after the cap. All other symbols have n_t ≥ 0. A sum has at least the n_t of each of its terms. So before the change n_t ≥ δ_t−v+a for every jet that occurs. If `first` is not set, v counts as 0 and n_t ≥ 0. If it is set: for f constant in t, δ_t = v = 0. For a spline scalar v ≤ nl ≤ 3, its degree p+nl−2 is ≥ 2nl−1 ≥ 3, and each of its functions has degree ≥ 2nl−1 ≥ 3 (`functions_on_cells`). So c_t ≥ 3 as soon as one spline scalar acts on the cell, and also for the cap (99, 99); then δ_t−v ≥ 0. If none acts, c_t = 1 and δ_t−v ≥ −2. So n_t < 0 before the change needs that every scalar in the amplitude is a spline scalar with v ≥ 2 that has only coefficients 0 on the cell. Then the amplitude and P are 0.
The change itself gives no negative number. By the bound for p_t it needs k = 2 and the term ψ = x·h(t) with e₀ = 1, v = 0; then p_t = −1. As j = 0, ψ enters the curl only through ω_φ = ∂_zv_ρ−∂_ρv_z, so the amplitude is ∂_ρω_φ, ∂_zω_φ or −ω_φ/ρ. The term r⁻²q·DV of ∂_ρv_z contains the jet of D²ψ, as V = −(Dψ+2ψ); in the three amplitudes a jet with a ≥ 2 remains. So n_t ≥ 2 before and n_t ≥ 1 after the change.

*The count in x.* A table entry F_ab with the factor ρ^p has a tuple with n_x and p_q; b counts the derivatives ∂_x. The final step multiplies by q^(p/2), so the amplitude has the number p+2p_q(F₀₀) for 2p_q. By `join_degrees` n_x+2p_q of a sum is the larger one, and p_q of a sum is the smaller one; in a product both add. x has (n_x, 2p_q) = (1, 0), q has (0, 2); r, 1/r, K, K1, K2 and constants have (0, 0).
(1) Put N_b = p+n_x+2p_q+b. A jet with b derivatives in x has n_x+2p_q ≤ 36+2+4−b (`leaf_degrees`), so N_b ≤ 42. A factor x raises the bound of all N_b by 1 and a factor q by 2 (also the terms from the product rule), ∂_x lowers it by 1, D and powers of r leave it, and ρ² = r²q leaves it (p falls by 2). So U, C ≤ 43 and V ≤ 42 for the components of `mode_components`; v_ρ, v_φ, v_z ≤ 44. ∂_ρ takes D and x∂_x with ρr⁻² (+1) or a factor ρ⁻¹ (−1), ∂_z takes xD and q∂_x (+1), the direction φ takes ρ⁻¹ (−1). So each derivative raises the bound by at most 1. For b = 0 this is conclusion 1.
(2) A table is 0 as a whole or in no entry, because no sum of symbols is simplified to 0. So if a factor or a derivative makes several terms from one table, all are there, and the least bound counts. Let e_b be an upper bound of p/2+p_q(F_ab) for all a; for b = 0 and the amplitude this is p_q. A jet has e_b ≤ max(2−b, 0). Then:
 - U is stored or is −∂_x(qψ), which contains 2xψ; so e₀ ≤ 2. V has e₀ ≤ 2. C is rω+s or (i/(jm))(DU+2U−∂_x(qV)), and −∂_x(qV) contains 2xV; so e₀ ≤ 2. Hence v_ρ, v_φ, with p = 1, have e₀ ≤ 2½. v_z = xU−qV, with p = 0, has e₀ ≤ 3. Its derivative ∂_x contains U, or, if U = 0, 2xV; so e₁ ≤ 2.
 - ∂_ρf contains pρ⁻¹f if p ≠ 0, so e₀ falls by ½. If p = 0 it is ρr⁻²(Df−x∂_xf), so the new e₀ is min(e₀, e₁)+½. ∂_zf contains r⁻¹xDf, so e₀ does not grow. Dividing by ρ lowers it by ½. The change ρ² = r²q leaves it.
 - So the gradient of v_ρ and v_φ has e₀ ≤ 2, 2, 2½ in the directions ρ, φ, z, and that of v_z has ≤ 2½, 2½, 3. The curl has e₀ ≤ 2½ for ρ and φ (p = −1 or 1) and ≤ 2 for z (p = 0). So its derivatives have e₀ ≤ 2 for ∂_ρω_ρ and ∂_ρω_φ, ≤ 2+½ for ∂_ρω_z, and ≤ 2½ in the directions φ and z. In a sum one table can be 0; then the bound of the other counts, and the larger one was taken. This is conclusion 2.
(3) In each F_ab p_q is an integer, so 2p_q of the amplitude has the parity of p. p is 1, 1, 0 for the velocity; ∂_ρ and the division by ρ change its parity, ∂_z does not, and a sum joins only equal parities (test in `bounds/cylinder_jets.py`, function `add`). This is conclusion 3. ∎

As a check these rules were followed (not the source) in a small program, for one to three scalars and all small exponents. It found the least values p_t = −2, p_s = −1, p_q = −1, n_t = −2, and p_t = −1 at the origin only in the three amplitudes named, with n_t ≥ 2. A second small program, for the count in x only, went through 6414 choices of scalars. It found the greatest values 44, 45, 45, 46 for n_x+2p_q and 6, 5, 6, 5 for 2p_q (velocity, curl, gradient, gradient of the curl), and the parities of conclusion 3.

**In Lean.** In `Audit/Common/`. `AmplitudeTrees.count_table` is conclusion 1 of "The count in x", on expression trees written there after `amplitude_expressions`. It assumes the numbers of the symbols and the test of `join_degrees`. `AmplitudeTrees.power_table`: from bounds on p_t of the symbols, p_t ≥ 0 if all scalars have order ≥ 2 (`omega`: 1), and p_t ≥ −1 with the term ψ of order 1. Both are stated for the case that every scalar of the harmonic is present, with one symbol for each name. That scalars are missing, or that several have the same name, is by hand: a missing scalar only takes terms away, several scalars add their terms, and a bound that holds for each term holds for the sum. `LeafDegrees` proves the tuples of x, q, r, K, K1, K2 of `NODE_DEGREES`. `LinearFlow.linear_flow`: for ψ = c·x·r with the phase weight 0 and r ≠ 0, the velocity is (−cρ, 0, 2cz), the gradient is diag(−c, −c, 2c), and the curl and its gradient are 0. Not in Lean: the tuples of the jets, conclusions 2 and 3, the sign of n_t, and that P is divisible.

**Read a second time** (30 December 2026). The proof by hand was done again step by step against the source: no error. As a trial, not a proof, the program's own text was run on 1500 random sets of scalars: the largest degrees and the least powers stayed within the bounds above, the parities held, and a negative n_t came only on the first cell.

**Used by.** `mode_on_box` (:317, :346). Through the stored exponents and degrees also `_sub_cell_suprema` (`bounds/second_model_suprema.py`) and `enclose` (`models/cell_models.py:590-745`).

**Open.** Nothing.

## `node_amplitudes` (lines 169-193)

**Assumes.**
- The grid has the contract of `ChebyshevGrid.__init__`, a tile is set. *Caller: `mode_on_box` (:315), from `rows_on_grid` (:283, :302).*
- `tile_table` gives, for each order, a table of the values of the basis functions with one error bound κ|h|+η, and with the inequality RN(η·(1+2⁻⁵⁰)) ≥ (1+2u)η₀+e* that `band_apply` needs. `coefficient_block` names all coefficients that act on the tile. *Caller: page `bounds/traced_modes.md`, conclusions of `TileGrid.tile_table` and of `TileGrid.coefficient_block`.*
- The rows and the columns of the block of coefficients are fewer than 2³¹, because the kernel behind `band_apply` counts them with 32 bits (`arith/kernels/balls.cuh:304`). *Caller: the count in the section of `TileGrid.coefficient_block`, page `bounds/traced_modes.md`.*
- The coefficients of a scalar are finite doubles, taken as exact. *Test: `bounds/second_model_state.py:115`; once more in `Ball.from_data`, `arith/balls.py:278-283`.*
- `band_apply` and `FusedKernel.run` return balls that enclose the exact sums and values if their inputs do. *Caller: contracts in `arith/balls.py` (:767-790, :634-674). The mode "keep the low parts" (:274) changes only which low words are kept; both versions enclose.*
- Such a radius is ≥ 2⁻¹⁰⁰⁰, +∞ or not a number. *Caller: the same contracts; the term stands in `arith/kernels/balls.cuh:319`, for products :122, for powers of two :182 and :193.*
- The library's modulus of a complex number has a relative error of at most 80u, up to an absolute error of 2⁻¹⁰⁷⁰. *Specification: section 8, L1 gives 5u+4u² in the normal range and an absolute error of at most 2.5·2⁻¹⁰⁷⁴ below it; source of PyTorch 2.9.1 with the CUDA table for `hypot`; 2⁻¹⁰⁷⁰ is 16 units there.*

**Concludes.** Outputs: the record of `amplitude_program`, and two new arrays H (complex) and R, each of size 24 × nodes in t × nodes in x of the tile. For each amplitude and each node, with A the exact amplitude at the exact node:
- amplitude in `index`: R is ≥ 2⁻¹⁰⁰⁰, +∞ or not a number. If H and R are finite, then |A−H| ≤ R;
- amplitude not in `index`: H = 0, R = 0, and A = 0 on the tile.

The fault word is not touched: these kernels set no bit.

**Computes.** For each scalar f = Σ c_IJ B_I(t)C_J(x), with all prefactors in the tables: first Y_I = Σ_J c_IJ ∂_x^b C_J(x) for the nodes x, then Σ_I D^a B_I(t) Y_I for the nodes t. The results are put in for the symbols; the kernel evaluates the 24 formulas in ball arithmetic, result (h, l, R₀). Then H = h and R = RN(RN(R₀+|l|)·(1+10⁻¹⁴)); the low word goes into the radius.

**Why.** If R is finite, so are R₀ and l, and then |A−h| ≤ R₀+|l|. The factor 1+10⁻¹⁴ is about 1+90u. It pays for the two roundings and for a modulus that is too small by 80u. The very small losses are covered by R₀ ≥ 2⁻¹⁰⁰⁰, as 2u·2⁻¹⁰⁰⁰ = 2⁻¹⁰⁵². ∎

**In Lean.** `node_amplitudes.batch_contract` (`bounds/NodeAmplitudesBatch.lean`) supplies the enclosure and the floor that `node_amplitudes.contract` assumes of the kernel ball, from `band_apply_run` and the compiled kernel (`KernelContract`, which is assumed), under the accuracy of the tables (`TableFits`). It also assumes that a ball without a low word has two zeros there.

**Used by.** `mode_on_box` (:315).

**Open.** Nothing.

## `chebyshev_transform` (lines 196-206)

**Assumes.**
- 1 ≤ n ≤ 100. *Test: :268, before the call; N_t+N_x ≤ 100.*
- With 300 bits Arb gives for each a_ki a ball of radius at most 2⁻²⁸⁸. *Source of FLINT 3.6.0 with a count (`Common/Assumptions.md`, section 8, L4); the program does not test the radius (:196-206).*
- The middle of an Arb ball is changed into a double with relative error ≤ 2u. *Specification: section 8, L3; source of python-flint 0.9.0 and documents of FLINT.*

**Concludes.** One output, an n × n array on the card with finite entries. Let a_ki = ((1 if k = 0, else 2)/n)·(−1)^k·cos(k(2i+1)π/(2n)).
1. If a_ki ≠ 0, the entry has relative error at most 2.1u. If a_ki = 0, the entry is at most 2⁻²⁸⁰ in size.
2. The exact matrix takes the values of a polynomial of degree < n at the points u_i of `chebyshev_zeros` to its coefficients in the basis T_0, …, T_(n−1).
3. Σ_i |a_ki| ≤ √2 for each k.

**Computes.** The formula for a_ki in Arb with 300 bits, then the double made from the middle.

**Why.** (1) All steps in Arb have radius ≤ 2⁻²⁸⁸, and a value a_ki ≠ 0 is at least 2⁻¹⁴ in size. (2) T_k(u_i) = (−1)^k cos(k(2i+1)π/(2n)), and the discrete orthogonality of the cosines. (3) By Cauchy and Schwarz, (2/n)·√n·(Σ_i cos²)^(1/2) = (2/n)·√n·√(n/2) = √2 for k ≥ 1; for k = 0 the sum is 1. ∎

**Used by.** `rows_on_grid` (:284, two calls), for `mode_on_box`.

**Open.** Nothing.

## `functions_on_cells` (lines 209-220)

For one axis, a space and the breaks of the mesh the function returns, for each cell of the mesh, the numbers of all basis functions that are not identically 0 on it, and the degree of each. *Spline space with parameters nl, p:* cell c of the space carries the p+nl−1 functions number c(p−1) to c(p−1)+p+nl−2. The first nl and the last nl have degree 2nl−1 (they carry the values and derivatives at the two ends), those between have degrees 2nl, 2nl+1, …, p+nl−2. *Constant space:* one function, number 0, degree 0.
*Assumptions:* each cell of the mesh lies in one cell of the space, *test* in `cell_of` (`orbit/bases.py:93-96`), and for a constant space in `cell_spans` (`bounds/traced_modes.py:223-226`). The functions are numbered in this way, *caller* `hermite_exact` (`orbit/bases.py:165-177`, exact test at :144-162; the test bounds the degree only by p+nl−2, the degrees 2nl+k follow from the factor (1−y²)^nl times a polynomial of degree k), and `hermite_values` is used with the same start at `bounds/traced_modes.py:291`. There are no other spaces (`bounds/second_model_state.py:51-57`). All in integers. *Used by* `active_cells` (:242, :243). A degree too low would be seen only by the test :359, and only if it changes a coefficient by more than its error bound.

## `active_cells` (lines 223-252)

**Assumes.**
- `functions_on_cells` names for each cell all basis functions that live there, with degrees that are not too low. *Caller: its section.*
- The matrix of a scalar has every coefficient ≠ 0 stored once, and none is "not a number". *Test: `bounds/second_model_state.py:113` (no index twice) and :115 (finite).* Stored zeros are harmless; :238 drops them.
- x0 is the number of the first angular cell with x ≥ 0. *Caller: `cell_rows` (:258-259, :263), the only one.*

**Concludes.** One output: for each harmonic with a velocity scalar three arrays over the cells (radial, angular with x ≥ 0). `act`, `deg_t`, `deg_x`.
1. If `act` is False on a cell, every scalar of the harmonic is 0 on this cell, and so are all 24 amplitudes.
2. Every basis function in t that occurs in a term with coefficient ≠ 0 on the cell has degree ≤ `deg_t`, in x ≤ `deg_x`. The maximum runs over all scalars of the harmonic.

Harmonics that are left out (:229) have no velocity scalar; the reader makes none (`bounds/second_model_state.py:104-107`).

**Computes.** For each scalar and cell the block of truth values "c_IJ ≠ 0", I over the functions in t and J over those in x that live on the cell. `act` = the block has a True. The degrees are maxima over the rows and the columns with a True. No threshold, no rounding.

**Why.** On the cell the scalar is Σ c_IJ B_I C_J over the functions that live there. If all these c_IJ are 0, it is 0. A term with c_IJ ≠ 0 marks its row I and its column J, so the degrees of B_I and C_J enter the maxima. The order of the four axes of the block at :245-250 was checked: cell in t, function in t, cell in x, function in x. ∎

**Used by.** `cell_rows` (:263). The result decides at :296-302 and :344 which harmonics get an entry, and at :346 the caps of the degrees. A cell wrongly marked as inactive would be left out of all bounds without any later test.

**Open.** Nothing.

## `cell_rows` (lines 255-279)

**Assumes.** The state, L₀, r_c and the breaks come from `read_second_model`: breaks sorted without repetition, in t from 0 to 1, in x from −1 to 1. *Caller: `cell_polynomial_unit` (:399), the only one, with `bounds/second_model_state.py:137`; the ends are tested in `data/read.py:124-128`, called at `bounds/second_model_state.py:55`.* The numbers of nodes are not given by the caller, so they are always formed here.

**Concludes.** Outputs: `meta`, the entries of `rows_on_grid`, the record `stats`. In `meta`:
- `tb`: the radial breaks. `xb`: the angular breaks with x ≥ 0; its first number is 0 (test :259), its last is 1. The point 0 is added to the breaks if it is missing.
- `modes`, `w`: for the harmonics in increasing order, number k has (j, j₂) with j₂ = (j+n)/2, and the weight −n. This is exact, as j+n = 2j₂.
- `L0`, `rc`, `m`, `beta_c`: the numbers of the data. `a` = RN(β_c/(2m)).
- `Nt`, `Nx`: with s the largest degree of a scalar in t or x, N_t = s+17 and N_x = s+11. Test :268: N_t+N_x ≤ 100, so s ≤ 36.

The mode "keep the low parts" is on during the work and off afterwards, also after an error (:274-279). It is a global switch; every value of it gives valid balls. The rows are cut off at the last radial cell (:262).

**Computes, Why.** Only sorting, integers and one rounded quotient. ∎ **Used by.** `cell_polynomial_unit` (:399). **Open.** Nothing.

## `rows_on_grid` (lines 282-307)

The function goes through the radial cells of the given rows in groups of at most three; a cell that begins at t = 0 is a group of its own (:292). For each harmonic it takes the smallest rectangle of cells that contains all active cells of the group, sets this tile and calls `mode_on_box`. Then `cell_entry` joins the parts of each cell.
*What the callers use:* (1) each pair (harmonic, active cell with x ≥ 0 in the rows) is treated exactly once; the groups do not overlap and cover the rows, and `mode_on_box` treats exactly the active cells of its rectangle. (2) A cell without an entry, or a harmonic not listed in an entry, is inactive, so all its amplitudes are 0 there. (3) In an entry the harmonics stand in increasing order, by the number in `modes`. (4) A tile never joins cell 0 with others.
*Assumptions:* the contract of `active_cells`, *caller* `cell_rows` (:263, :276); `rows` is a range first < end inside the mesh, *test* in `row_ranges` (:419-421) and :262. The test of the fault word (:304) adds nothing for this file, because the kernels used here set no bit. *Used by* `cell_rows` (:276).

## `mode_on_box` (lines 310-365)

**Assumes.**
- The contracts of `node_amplitudes`, `counted_degrees`, `prefactor`, `chebyshev_transform` and `active_cells`. *Caller: `rows_on_grid` (:303), the only one, with the matrices of :284 and the activity of the same harmonic.*
- n_t < N_t and n_x < N_x. *Test :325, for the degrees that serve the whole tile.*
- The prefactors lie in [2⁻⁵⁰⁰, 2⁵⁰⁰] in all rows and columns of nodes that meet an active cell. *Test :327-329. "Not a number" and infinity fail.*
- The count for a single cell has the same powers as the count for the tile, and no higher degrees. *Test :351.*
- In each spline space the first inner radial break is ≥ 10⁻³ and the last one ≤ 1−10⁻⁵; an angular cell has half width ≥ 2·10⁻⁴; L₀, r_c ≥ 10. *Data check: `defect/ranges.py:57, 60, 75`, for this field by :298-303.* It is used only for losses among very small numbers.
- The two matrix products at :337 are formed one after the other, each as a sum over one index. *Specification: section 8, L2; documents and source of PyTorch 2.9.1. If the package `opt_einsum` is installed: its source, versions 3.3.0 and 3.4.0, with a short count that the other order always costs more operations, so it is never chosen.* This is the most important point of this page: with the other order one sum would have up to 2500 terms, and the count of Why would give 5000u·`largest`, where only 810u are there.
- **(B)** for each number C of these two products. Let a_k b_k be its J real products (J = N_t or N_x), Σ their exact sum and S = Σ|a_k b_k|. If C is finite, then all factors are finite, |C−Σ| ≤ (J+1/20)u·S + J·η/2, and C = 0 if S = 0. If C = −∞, then some a_k b_k < 0. If C is not finite, then some factor is not finite or S ≥ (1−2⁻²⁸)·2¹⁰²². Nothing else is assumed about how cuBLAS forms a number. In Lean `mode_on_box.sum_of_products` is any number with `Checked true` (`Audit/Common/CheckedProduct.lean`; there the loss is J·η/2·(1+u)^J). *Specification: `Common/Assumptions.md`, section 5, row "Matrix products": for the certified run checked for every number of these products (`checks/cublas/`: script, proof by hand, result: passed); for another run assumed, supported by trials (P4).*
- The library's quotient complex/real errs by at most 16u and its modulus by at most 5u+4u² ≤ 5.1u, relative to the exact modulus, up to an absolute error of 2⁻¹⁰⁷⁰ for very small results. *Specification: section 8, L1, also for very small results; source of PyTorch 2.9.1.* If a part of H is not finite, a part of the quotient is not finite; and 0/g is 0. *L1 too. The second one is used only for n_t = −2.* Its maximum over two axes hands on "not a number". *Specification: section 8, L6; source of PyTorch 2.9.1.* *Specification for the rest:* rounded real operations, sums in any order (section 5 there).

**Concludes.** Outputs: for each active cell of the rectangle one part is appended to `cells`; the report numbers `beyond_degree` and `negative_q_power` in `stats` change; new items in the memories of the grid and of the record. Nothing is returned. A part has the number of the harmonic, and for each of the 24 amplitudes the exponents, the degrees (n_t, n_x), C, δ and `largest`.
For an amplitude in `index` with finite δ and finite C:
1. with the exact coefficients c_ab of A on this cell as in "an entry holds", |C_ab−c_ab| ≤ 0.9·δ for all a, b;
2. C_ab = c_ab = 0 unless a ≤ n_t and b ≤ n_x;
3. δ ≥ 2⁻¹⁰³⁵, so δ > 0; also δ ≥ 0.99·10⁻¹³·`largest` and |C_ab| ≤ 2.01·`largest` + 2⁻¹⁰⁶⁴, hence δ ≥ 10⁻¹⁴·|C_ab| (used by `models/cell_models.py:175-176`);
4. `largest` is the maximum on the cell of the computed |V|, see below. That all C_ab are 0 if it is 0 is not concluded here; `range_summary` counts the exceptions.

For an amplitude not in `index`: exponents, degrees, C, δ and `largest` are 0, and A = 0 on the tile. If δ or C is not finite nothing is claimed; `range_summary` counts this and `require_ranges` then stops the unit.

**Computes.** Exact object: c = 𝒜_t·(A/G at the nodes)·𝒜_xᵀ, with G the product of powers and 𝒜 the exact matrices of `chebyshev_transform`. Steps, for the nodes of a cell:
- g = RN(g_t·g_x), V = H/g, E = RN(RN(RN(R/g)·(1+10⁻¹⁵)) + RN(|V|·10⁻¹⁵));
- C = A_t·V·A_xᵀ with the stored matrices, separately for the real and the imaginary part;
- `largest` = max|V|, e = max E, δ = RN(RN(RN(4e)+RN(10⁻¹³·`largest`))·(1+10⁻¹²)).
- Test :359: outside the degrees |C_ab| ≤ δ(1+10⁻⁹). Then these C_ab are set to 0. The conclusions do not need this test, since c_ab = 0 there. It is a check of the counted degrees; "not a number" fails, δ(1+10⁻⁹) = +∞ passes.
- *n_t = −2.* The mask at :356 is formed with the end n_t+1. For n_t = −1 it is empty, which is right. For n_t = −2 the end is −1, and Python counts it from the back: all rows but the last are marked as inside. So for this amplitude nothing is set to 0 and the test sees only the last row and the columns above n_x. No harm comes from it: all coefficients of its scalars are 0 on the cell, so H = 0 and C = 0 without error.

**Why.** Take one active cell and one amplitude in `index`, with δ and C finite. C means the stored numbers, after those outside the degrees were set to 0. X_rs is the exact A/G at node (r,s) of the cell, e and L = `largest` are as above, η = 2⁻¹⁰⁷⁴, α = 2⁻¹⁰⁷⁰ = 16η.

*Which polynomial.* The tuples for the tile and for the cell both hold on this cell, and by test :351 they have the same powers, so the same G and the same P = A/G. P has the degrees n_t, n_x of the cell. They are not above those of the tile, so they are < N_t, N_x. By conclusion 2 of `chebyshev_transform`, used in t and in x, c = 𝒜_t X 𝒜_xᵀ are the coefficients of P in the basis T_a(τ)T_b(ξ). So c_ab = 0 unless a ≤ n_t and b ≤ n_x.

*The case n_t < 0.* Then P = 0, so all c_ab = 0, and the stored C_ab are 0, see *Conclusion 2*. So conclusion 1 only says δ ≥ 0. From here to *Sum* let n_t ≥ 0.

*Nothing is infinite.* δ finite gives e and L finite, so E and |V| are finite at every node (L6), hence also R. If one part of some V_rs were infinite or not a number, so would be this part of Σ_r A_ar V_rs for every a, also where A_ar = 0, and then this part of every C_ab. But C₀₀ lies inside the degrees, as n_t, n_x ≥ 0, and is finite by assumption. So V is finite, and therefore H. By the contract of `node_amplitudes`, |A−H| ≤ R.

*Division.* The cell is active, so its rows and columns pass test :327-329. By `prefactor`, g_t and g_x have relative error ≤ 3.01u and lie in [2⁻⁵⁰⁰, 2⁵⁰⁰]. So their product stays in the normal range, and g = G(1+ε) with |ε| ≤ (1+3.01u)²(1+u)−1 ≤ 7.1u. The quotient gives |V−H/g| ≤ 16u|H/g|+α, so |H/g| ≤ (|V|+α)/(1−16u). With X = (A/g)(1+ε):
 |V−X| ≤ |V−H/g| + (1+7.1u)·R/g + 7.1u·|H/g| ≤ (1+7.1u)·R/g + 23.2u|V| + 1.1α.
The number 1+10⁻¹⁵ is stored as 1+10u. E has three roundings above R/g, and (1−u)³(1+10u) ≥ 1; the losses near 0 are below 1.1η. So R/g ≤ E+1.1η, and
 |V−X| ≤ (1+8u)e + 23.2u|V| + 1.2α.

*Transform.* Σ_r|a_ar| ≤ √2 for both matrices, so 𝒜_t Z 𝒜_xᵀ has entries ≤ 2·max|Z|. Let M = max|V|. The modulus gives M ≤ (1+5.1u)L+1.1α. So |𝒜_t V 𝒜_xᵀ − c| ≤ 2(1+8u)e + 46.4u·M + 2.4α.

*Rounding in the products.* Each part of V is multiplied by one matrix, then by the other, in two products whose numbers of terms J₁, J₂ are N_t and N_x, J₁+J₂ ≤ 100. By (B) each product errs by at most (J+1/20)u times the sum of the moduli of its terms, apart from very small numbers, and the error of the first one passes through the second sum. With the errors 2.1u of the two stored numbers, a term a_ar V_rs a_bs has a total factor within (1+(J₁+1/20)u)(1+(J₂+1/20)u)(1+2.1u)²−1 ≤ 104.4u of 1. For each part the error is ≤ 104.4u·Σ|a_ar||a_bs||part of V_rs|. For both parts together, by the triangle inequality in the plane, it is ≤ 104.4u·Σ|a_ar||a_bs||V_rs| ≤ 208.8u·M. A stored number that stands for a = 0 is ≤ 2⁻²⁸⁰; all of them together change C by less than 2⁻²⁷⁰M. Very small products add at most J·η/2 to an entry: at most 89η/2 in one product and 83η/2 in the other, and what comes from the first one is multiplied by at most √2·(1+103u) afterwards. This is ≤ 105η for each part, ≤ 149η for C.

*Sum.* 46.4u+208.8u = 255.2u, and 2.4α+149η < 2⁻¹⁰⁶⁵. So
 |C_ab−c_ab| ≤ 2.01e + 256u·L + 2⁻¹⁰⁶⁴.

*The bound δ.* 4e is exact. 10⁻¹³ is stored as 900.7u, and one product loses at most a factor 1−u or η/2. The last factor 1+10⁻¹² pays for the rounding of the sum and for its own. If the sum is below 2⁻¹⁰²², it is exact, and the last product does not go below it. So δ ≥ 4e+900u·L−η, and 0.9δ ≥ 3.6e+810u·L−η.

*e is not too small.* Take the first node of the cell in t and in x. It lies at the lower end plus (1−cos(π/(2N)))/2 times the width, N ≥ 11, so at most 0.0051 of the width. Let the cell be [t₀,t₁] × [x₀,x₁]. t₀ < 1 is 0 or an inner break, so 1−t₀ ≥ 10⁻⁵ and 1−t ≥ 0.99·10⁻⁵; in the same way 1−x₀ ≥ 4·10⁻⁴ and q ≥ 1−x ≥ 3.9·10⁻⁴. By `counted_degrees` p_t ≥ −2, p_s ≥ −1, p_q ≥ −1, p_d ≥ 0. Here d ≥ L₀²r_c²/(L₀²+r_c²) ≥ 50, so d^(−p_d) ≤ 1. If t₀ = 0, then p_t ≥ 0, so t^p_t(1−t)^p_s ≤ 1.02·10⁵. Otherwise t ≥ 10⁻³, and this number is ≤ 2·10⁶ for t ≤ 1/2 and ≤ 4·1.02·10⁵ for t > 1/2. With q^(−1) ≤ 2600 this gives G ≤ 2³³, so g ≤ 2³⁶. As R ≥ 2⁻¹⁰⁰⁰, the exact R/g is ≥ 2⁻¹⁰³⁶. Rounding keeps order, so E ≥ 2⁻¹⁰³⁶ there, and e ≥ 2⁻¹⁰³⁶.

*Conclusion 1.* 0.9δ minus the bound of |C_ab−c_ab| is ≥ 1.59e−2⁻¹⁰⁶⁴−η > 0.

*Conclusion 2.* c_ab = 0 outside the degrees was shown. C_ab is set to 0 there. For n_t = −1 the mask is empty, so this is every C_ab. For n_t = −2 all C are 0 before, see Computes. (A jet formed only from coefficients 0 is 0 with both words 0, and sums and products with 0 and finite numbers give 0, so H = 0 without error; then V = 0/g = 0 and C = 0.)

*Conclusion 3.* δ ≥ 4e, rounded twice with a factor ≥ 1, so δ ≥ 2⁻¹⁰³⁴. If 10⁻¹³·L ≤ 2⁻¹⁰³⁴, then δ ≥ 0.99·10⁻¹³·L is clear. Otherwise the product 10⁻¹³·L is rounded with a relative error ≤ 2⁻⁴⁰, and δ is not below it. Next, |C_ab| ≤ 2M+208.9u·M+149η ≤ 2.01L+2⁻¹⁰⁶⁴ (C_ab = 0 if n_t < 0). So 10⁻¹⁴|C_ab| ≤ 2.01·10⁻¹⁴·L+2⁻¹¹⁰⁰. The first term is ≤ 0.21δ, the second ≤ 0.09δ, by the two lower bounds of δ.

*Conclusion 4* is the definition. *An amplitude not in `index`:* V and E are never filled, so they are 0, and everything made from them is 0; A = 0 is the contract of `node_amplitudes`. The cells of the tile do not mix: the arrays are cut into one block N_t × N_x for each cell, in the order in which the nodes are stored, so bad numbers in an inactive cell do no harm. ∎

**In Lean.** `mode_on_box.ball_of_batch` (`bounds/NodeAmplitudesBatch.lean`) supplies the hypotheses `ball` and `floor` of `mode_on_box.contract` in the same way. Not supplied: `poly`, `degrees`, `dx_lo` (`counted_degrees` has no Lean) and `zero` (n_t = −2; needs that the compiled kernel keeps zeros).

**Used by.** `rows_on_grid` (:303). The factor 0.9 is used by `cell_entry`, whose own roundings need a little room.

**Open.** Nothing in the proof. (B) for the products at :337 is the statement taken from them (`Assumptions.md`, section 5, row "Matrix products"; [P4](../Common/Sources.md#p4)); for the certified run it was checked for every number of these products (`checks/cublas/`: script, proof by hand, result: passed).

## `cell_entry` (lines 368-387)

**Assumes.** The list has at least one part, and each part has the conclusions of `mode_on_box`. *Caller: `rows_on_grid` (:306), the only one, only for lists that are not empty.* The degrees are < 100. *Test :325 and :351.* Also n_t ≥ −2 and n_x ≥ 0. *Conclusions of `counted_degrees`.*

**Concludes.** Outputs: the returned record, and changed report numbers in `stats` (number of parts, bytes, largest degrees, largest ε/`largest`). In the record, for each harmonic of the cell and each of the 24 amplitudes: `mode`, `exponents`, `degrees`, `err_coef` = δ and `largest_value` unchanged from the parts; `coefficients` = C, filled up with 0 to a common size; `err_sum` = ε. With h harmonics the shapes are h×24×N_T×N_X for the coefficients, h×24×4 for the exponents, h×24×2 for the degrees, h×24 for ε, δ and `largest_value`. N_T−1 and N_X−1 are the largest degrees in the cell, so all degrees are smaller than the sizes, 1 ≤ N_T ≤ N_t and 1 ≤ N_X ≤ N_x. (N_T ≥ 1: some scalar acts on the cell, and the velocity component that contains it has n_t ≥ 0.) If the numbers are finite:
1. the entry holds, even with |C_ab−c_ab| ≤ 0.9·δ, with one exception, n_t = −2, see below. (The factor 0.9 is used by `models/cell_models.py:164` and, together with 2, by `_sub_cell_suprema`, `bounds/second_model_suprema.py`, step 4 of its Why, as Σ|C_ab−c_ab| ≤ 0.901·ε.)
2. ε ≥ (n_t+1)(n_x+1)·δ·(1−2⁻³⁸) if n_t ≥ −1, and ε = 0 for an amplitude that is not in `index`;
3. ε ≥ 0, unless n_t = −2.

*The exception.* n_t = −2 is possible only in the cell at the origin, for an amplitude that is 0 there (see `counted_degrees`). Then C = 0, and ε = −(n_x+1)δ up to rounding is negative, of size below 2⁻⁷⁰⁰. Such an entry does not hold; see Why, also for the reason why a run that ends with PASS has no such entry. For n_t = −1 we get ε = 0, which is right.

**Computes.** ε = RN(RN(RN(δ·(n_t+1))·(n_x+1))·(1+10⁻¹²)).

**Why.** At most (n_t+1)(n_x+1) coefficients are ≠ 0, each with error ≤ 0.9·δ. So the sum of errors is ≤ 0.9(n_t+1)(n_x+1)δ. The three roundings lose a relative part of at most 2⁻³⁸, also for very small numbers, because δ ≥ 2⁻¹⁰³⁵ is a multiple of 2⁻¹⁰⁷⁴ with at least 2³⁹ units. ∎

*Remark: a mistake in the program that gives no wrong bound in a run that ended with PASS.* For n_t = −2 the bound ε is negative (:373). *Smallest example:* one harmonic with j = 0; ψ has only the term c·x·t(1−t)^e₁, which is constant in both spline variables; the swirl has one spline scalar with nl = 3 whose first three rows of coefficients vanish; in the first radial row it acts on the cell (0,j′) but not on (0,j). On (0,j) the cap is 1, so the component v_φ, with the swirl alone and no derivative, has n_t = 1−3 = −2 and n_x ≥ 0. There v_φ = 0, C = 0, δ > 0, and ε ≈ (−1)(n_x+1)δ < 0. With ω in place of the swirl it is the same. For j ≠ 0 it cannot happen, since each of the 24 amplitudes contains all scalars of the harmonic. *Who relies on it:* `models/cell_models.py:138` tests ε ≥ 0 and stops the program when it reads this cell. `bounds/second_model_suprema.py:290-293, 341-342, 433` has no such test, and it does not see the amplitude as absent. But no bound becomes smaller there, although ε is added to rows of coefficients. C = 0, so every number made from this component is ε times a factor ≥ 0, and each is squared in a root of a sum of squares (`rss`, :308-310) before anything is added to it (:397, 399, 538, 621, 629-630, 683-684, 707-709, 718 of that file; see *Coefficients* under `_sub_cell_suprema` on its page). So the only effect is a stop: at `models/cell_models.py:138`, or, if a bound becomes infinite, at `weights/tail.py:85` or `:92-94`. The data checks leave only this one term constant in t (`data/read.py:390-396, 438`, for this field from `adjoint/second_model_stage.py:17`). The larger of 0 and n_t+1 at :356 and :373 would remove the point.
  *A run that ended with PASS did not have the case.* This is a later test, `models/cell_models.py:138`, in the stage `cell_models`.
  (1) *The end needs it.* PASS is printed only after all stages (`driver/run.py:272-282`), and `final.py:115-116` reads this stage.
  (2) *It sees every cell with the case.* The case occurs only for i = 0 with t₀ = 0. The cells of the count fill the square [0,H₀]² (page `cells/skeleton.md`, `quadtree_of`), so one box has the origin as corner. The stage treats every box (`models/stage.py:87-89, 112-124`). For this box the list of pieces has at least one piece for each pair (0,j): all angular cells are visited (`holds/covers.py:88`), and each gets a piece at :93. For each pair the cell is loaded (`models/cell_models.py:473`), and all its harmonics and amplitudes are tested for ε ≥ 0. In the case ε < 0 strictly, since n_t+1 = −1, n_x+1 ≥ 1 and δ ≥ 2⁻¹⁰³⁵.
  (3) *It is the same number.* `models/stage.py:67-77` reads the stored `err_sum`, and that is the number handed to `bounds/second_model_suprema.py` (conclusion 3 of `cell_polynomial_unit`).
  (4) *No circle.* The test looks only at the stored number.
  So it remains a mistake of the function, but it gives no finished run with such an entry.

**Used by.** `rows_on_grid` (:306). The record is read at `bounds/stage.py:64-67` for `_sub_cell_suprema` and, from the store, at `models/stage.py:75-77`. Both use that the entry holds, with the factor 0.9 of conclusion 1. `bounds/second_model_suprema.py:292` treats an amplitude as absent if all C = 0 and ε = 0; by conclusion 3 of `mode_on_box` and by 2 this happens only if it is exactly 0. `models/cell_models.py:161-163` tests once more that C = 0 beyond the degrees and (n_t+1)(n_x+1)δ ≤ ε(1+10⁻¹²).

**Open.** Nothing.

## `cell_polynomial_unit` (lines 396-409)

**Assumes.** `rows` is one of the pairs of `row_ranges`. *Caller: `bounds/stage.py:54`, the only one; the unit names are made at :47 and read back at :53.* `read_second_model` gives the field Wˢ as harmonics with their scalars. *Caller: its contract, `bounds/second_model_state.py:68-137`.*

**Concludes.** Outputs: the returned pair (`meta`, entries), and the stored files `row_i` for each radial cell i of the unit, with names "j:field", 0 ≤ j < number of angular cells, and `cell_polynomials` (mesh, harmonics, parameters, `stats`, `ranges`). If the call returns:
1. for each cell (i,j) with x ≥ 0 in the rows, each harmonic and each amplitude: the conclusions of `cell_entry` hold (with the one exception there, which a run with PASS does not have), or the harmonic is not listed for the cell and is 0 there. No harmonic is listed twice in a cell, and the numbers of harmonics are positions in `modes`. On the cells at t = 0 all p_t ≥ 0. The stored exponents are those used at the nodes (test :351);
2. all stored numbers of the entries are finite, and the other conclusions of `require_ranges` hold;
3. the stored numbers are the returned ones, under the names "j:field". *Standing assumption: doubles are stored and read back exactly.*

A cell without an active harmonic has no item in its row. Both readers take this as "0 on the cell" (`bounds/second_model_suprema.py:275`, `models/cell_models.py:127`).

**Computes.** Reads the data, calls `cell_rows`, `range_summary`, `require_ranges`, and stores. **Why.** From the sections of these functions. The tests stand before the first store, so nothing is stored from a failed call. ∎

**Used by.** `bounds/stage.py:54`. The stored files are read at `models/stage.py:61-77`, `bounds/stage.py:113`, `checks/data_conditions.py:761-791` and `:1568-1583` (mesh, L₀, r_c, N_t, N_x, `rows`, exponents, sizes of the coefficients), `checks/side_conditions.py:164-169` (`cell_modes`). **Open.** Nothing.

## `row_ranges` (lines 416-422)

The function returns the fixed list of eleven pairs at :412-413. *Test* :419-421: the first pair begins at 0, each next one begins where the last one ends, none is empty, and the last one ends at the number of radial cells of the data. So the pairs cut the radial cells into disjoint pieces that together are all. The number of cells comes from `radial_breaks` (`bounds/second_model_state.py:140-149`), not from the mesh that `cell_rows` uses. `radial_breaks` also counts the spaces of members that `read_second_model` leaves out (:99-101). If the two meshes differed, a later test would see it: the mesh of the pieces must reach from 0 to 1 without a gap (`bounds/second_model_suprema.py:751`, `:812-815`). *Used by* `bounds/stage.py:47`, `checks/side_conditions.py:162`, `models/stage.py:60`.

## `range_summary` (lines 425-475)

**Assumes.**
- The entries and `meta` are those of `cell_rows`. *Caller: `cell_polynomial_unit` (:400), the only one.*
- Exponents are finite. *Caller: `counted_degrees`, integers and halves.*
- The library's binary logarithm and cosine have relative errors of at most 2⁻⁴⁰, and Python's square (1−t_mind)² (:465) of at most 5u. *Specification: section 8, L7 for the logarithm of NumPy (on processors with AVX512, as in the certified run, two trials, ≤ 1.02u; otherwise the manual of the GNU C library) and for its squares (:462, one rounded product); L10 for the cosine, the power and the one logarithm (:465) of Python (≤ 5u).* It matters only for the limits ±900, far from the range of doubles.
- 10 ≤ L₀ ≤ 100 and 10 ≤ r_c ≤ 200. *Data check `defect/ranges.py:74-76`, run for the second model at `:298`. It runs later.*
- N_t ≤ 89 and N_x ≤ 83. *Test :268 (N_t + N_x ≤ 100); by :266-267 N_t ≥ 17 and N_x ≥ 11, because the only call of `cell_rows` (:399) gives no numbers of nodes.*
- The outer cells are not too narrow, |p_t|+|p_s|+p_d+2|p_q| ≤ 147. *Data checks `defect/ranges.py:57, 60`; `checks/data_conditions.py:807-812`. Both run later.*

**Concludes.** One output, a record of nine numbers. Call a pair (harmonic, amplitude) of a cell *present* if `largest_value` > 0.
- `violations`: the number of stored numbers in C, ε, δ and `largest_value` that are not finite, plus the pairs with some C ≠ 0 although `largest_value` > 0 is false, plus the present pairs with ε < δ. A part of C that is not a number is counted in the first sum.
- `components`: the number of present pairs. `largest_value_min`, `largest_value_max`, `err_coef_min`: the least and the greatest `largest_value` and the least δ over present pairs, if `violations` = 0. `err_sum_over_largest_max`, `smallest_coefficient_part`: for the report only.
- `prefactor_log2_min`, `prefactor_log2_max`: up to 10⁻³, a lower and an upper bound for log₂ of the product of powers at all nodes of the cells, over all present pairs.

If no pair is present, minima are +∞ and maxima are 0 or −∞. The exceptional case of `cell_entry` is not counted as a violation, since `largest_value` = 0 there; so `require_ranges` does not see it.

**Computes.** Minima, maxima and counts, exact. For the logarithms: in a cell t, 1−t and q are monotone, and d has its only minimum at t = r_c²/(L₀²+r_c²). So the extremes of each of the four factors at the nodes lie between the values at the two outermost nodes and, for d, this minimum. The four least terms are added, and the four greatest.

**Why.** Only the logarithms need a count. N_t ≤ 89 and N_x ≤ 83, so 1−cos(π/(2N)) ≥ 1.5·10⁻⁴. The two checks of `defect/ranges.py` (:57-63) test each mesh of the data. The cells here come from all breakpoints together, and their first and last cells in t and in x are end cells of one of these meshes, or are wider. At the outer nodes t ≥ 7·10⁻⁸, 1−t ≥ 7·10⁻¹⁰, q ≥ 3·10⁻⁸. The computed t and x have absolute errors of a few u, so the relative errors of t, 1−t, q, d are below 10⁻⁶, and each logarithm is wrong by less than 2·10⁻⁶ besides the library's own error. Times 147 this is below 10⁻³. My count by hand, read once.

**Lean.** `bounds.cell_polynomials.range_summary.contract` covers only `prefactor_log2_min` and `prefactor_log2_max`: for each present pair they bound log₂ of the product of powers, up to 10⁻³, everywhere between the outermost exact nodes of its cell. It assumes t ≥ 7·10⁻⁸, 1−t ≥ 7·10⁻¹⁰ and q ≥ 3·10⁻⁸ at these nodes (they follow from the data checks: a node is at least (1−cos(π/(2N)))/2 of the cell away from its ends; with N_t ≤ 89, N_x ≤ 83 and the least widths 10⁻³, 10⁻⁵ and 4·10⁻⁴ this gives t ≥ 7.7·10⁻⁸, 1−t ≥ 7.7·10⁻¹⁰, q ≥ 3.5·10⁻⁸; calculated twice, not in Lean); the other seven numbers and the case without a present pair are not covered.

**Used by.** `cell_polynomial_unit` (:400); the record goes to `require_ranges`, and through the store to `join_range_summaries` (`bounds/stage.py:115`).

**Open.** Nothing.

## `join_range_summaries` (lines 478-482)

From the records of the parts the function makes one record: `components` and `violations` are added, the four least values become the minimum, the other three the maximum. So the joined record passes `require_ranges` exactly if each part passes. *Reason:* the counts are integers ≥ 0, and each of the other tests is a one-sided limit on a minimum or on a maximum. *Assumptions:* at least one part, and none of the tested numbers is "not a number" (Python's minimum could lose it); *caller* `bounds/stage.py:115`, with parts that passed `require_ranges` in their unit (:401), where such a number fails. `err_sum_over_largest_max` and `smallest_coefficient_part` are not tested; nothing reads them. *Used by* `bounds/stage.py:115`.

## `require_ranges` (lines 485-490)

**Assumes.** The record is from `range_summary` or `join_range_summaries`. *Caller: `cell_polynomial_unit` (:401) and `bounds/stage.py:116`, the only ones.*

**Concludes.** No output. If the call returns, then for all entries that the record covers:
1. all C, ε, δ and `largest_value` are finite (*test* :487);
2. if `largest_value` = 0, then all C of this amplitude are 0; if it is > 0, then ε ≥ δ (:487);
3. if `largest_value` > 0, then 2⁻⁴⁰⁰ ≤ `largest_value` ≤ 2⁴⁰⁰ (:488) and δ ≥ 2⁻⁴⁶⁰ (:489);
4. for the present pairs, log₂ of the product of powers at the nodes lies in [−900, 900], up to the error in `range_summary` (:490).

A comparison with "not a number" is false, so such a record does not pass. A record without present pairs passes; then only 1 and 2 say something. For amplitudes with `largest_value` = 0 nothing is said about the size of δ and ε.

**Computes, Why.** Four tests; the conclusions are the definition of the record. ∎

**Used by.** `cell_polynomial_unit` (:401), before anything is stored, and `bounds/stage.py:116` for all units together, which by `join_range_summaries` is no new test. The later functions need conclusion 1. For small numbers they have their own tests: `bounds/second_model_suprema.py` runs under the range monitor, and `models/cell_models.py:136-150` tests again.

**Open.** Nothing.

## Other functions

| function | class | remark |
|---|---|---|
| `amplitude_expressions.jets` (45-47) | part of `amplitude_expressions` | puts the derivatives D^a ∂_x^b, a+b ≤ 2, of a component into a table |
| `counted_degrees.leaf` (154-155) | part of `counted_degrees` | takes the tuple of 1/r, q^(1/2), q^(−1/2) from the table :31-35, all others from `leaf_degrees` |
| `range_summary.F` (470-472) | part of `range_summary` | adds the four least or the four greatest logarithms |
| `merge_stats` (390-393) | glue | sums and maxima of report numbers, called at `bounds/stage.py:114`; only `cell_modes` is compared again, from the units, at `checks/side_conditions.py:157-170` |
