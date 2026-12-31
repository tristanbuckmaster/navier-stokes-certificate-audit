# orbit/suprema.py

On each cell of the grid the file bounds a field W for all times and angles, in two ways: by the supremum of the sum of the moduli of its modes, and by a number for ∫|∇W|³. The suprema are pass S (tangents) and pass F (derivatives of the centre in κ, beyond R_m) of `defect/defect.py`, and the second sweep of `adjoint/second_model.py`; the integrals are pass H. They become U_sup, far_sup, far_gradL3, gradU_L3 (`defect/defect.py:219-224`) and d_0 (`adjoint/second_model.py:218-223`), which `final.py:546-558` reads.
**Fields.** t = R/(L0+R), x = cos θ, q̂ = 1−x², d(t) = L0²t² + r_c²(1−t)². A *cell* is a rectangle [a,b]×[x_a,x_b] in [0,1]². A field is Σ_k mult_k·Re(A_k(t,x)·e^{i(k·α + κ·w_k·f(R))}) with pairs of whole numbers k = (j₁,j₂), the *keys*; w_k = j₁−j₂; mult = 1 for (0,0), else 2; α = (α₁,α₂) are two angles. *Slots:* 0-2 are the velocity, 20-28 the nine components of R∇W. For fixed κ the phase only moves α₁ and α₂ in opposite directions, so it changes no modulus and no mean over an angle. A *power* e is a list of factors κ.
**Numbers.** u = 2⁻⁵³, η = 2⁻¹⁰⁷⁴, RN is rounding to nearest. "Ball" and "encloses" are as in `Audit/Common/Words.md`, section 2; "section 8, L1" and the like are entries of `Audit/Common/Assumptions.md`; (P) is the error bound of `arith/fma_products.py` for a matrix product; a "valid degree tuple" is as on the page of `orbit/box.py`. A line number without a file belongs to this file.
**Common suppliers.** No range monitor runs in these stages (`driver/stages.py:70-71`), so losses of very small numbers are counted below. All work runs on one stream, so no report in the fault word is lost. Arrays go to the card through `on_card` (`orbit/cell_grid.py:27-29`); that such a copy is safe stands in documents (`Audit/Common/Assumptions.md`, section 8, L12), and everything here rests on it.

## `covering_radius` (lines 38-46)

Exact, in Arb with 300 bits. Let y₁, …, y_N be the nodes of the Gauss rule on [0,1] and θ_i = arccos(2y_i − 1). The function returns an exact number δ with this property: **every θ in [0,π] is at distance at most δ from some θ_i.** It is the upper end of the largest of θ_first, π − θ_last and all half gaps between neighbours in the list. *Assumptions:* N ≥ 1 and `gauss_legendre_01` returns enclosures of the N nodes (*its section on the page of `orbit/tables.py`; the only caller, :90, has N ≥ 8 by :62 or a node number of the grid*). The order of the list does not matter: a point between the first and the last angle lies between two neighbours of the list whose half gap is counted. For N = 1 there is no gap, and the first two numbers suffice. If Arb gave "not a number", the test :91 would fail. The caller uses only the property in bold.

**Open.** Nothing.

## `plan_suprema` (lines 49-65)

Whole numbers only. `cell_suprema` rests on its degrees, so it is written like a contract.

**Assumes.**
- `plan_families` keeps its contract: each slot that is not formally 0 has a tuple (n, p_t, p_s, p_d, m, p_y, p_v), valid for every field and key: A = (polynomial of degree n in t, m in x)·t^{p_t}(1−t)^{p_s} d^{−p_d}(1−x)^{p_y}(1+x)^{p_v}. *`orbit/box.py:59-77`, its conclusion 2.*
- The grid stands on a cell. *Caller: `sweep`, `orbit/box.py:886-889`.*

**Concludes.** One output, nothing (None) or a plan; no field of the grid is changed except its remembered tables.
1. *None* only if no slot is left. Then the velocity (kind "v"), or velocity and R∇W (kind "vG"), of every field in the list is exactly 0 on the cell, for each power of κ. `adjoint/second_model.py:211` relies on this, since it demands no coverage; `defect/defect.py:367-384` tests coverage besides.
2. In a plan let P be the largest p_d and ρ the exponent of R (0 or 1). For each slot, field and key, **R^ρ·d^P·A is a polynomial in t and x of degrees at most `degree`**. No negative power of t, 1−t, 1−x, 1+x is left. *Test :56-57.*
3. `nodes` are two multiples of 8, at least 8. They are a proposal. The test :91 decides if they suffice, so the factor `ov` (5 or 3) needs no assumption.
4. `d_power` = P, `r_power` = ρ, and `fam` is the result of `plan_families`. The entries for the angles, the cost and the size of a row only steer the work.

**Computes.** The degree in t is the maximum of n + p_t + p_s + 2(P − p_d); the factor R^ρ = L0^ρ t^ρ(1−t)^{−ρ} adds ρ and takes away ρ. The degree in x is the maximum of m + p_y + p_v. The node number is the wanted number rounded up to a multiple of 8.

**Why.** d is a polynomial of degree 2. Multiply the formula for A by R^ρ d^P; by the test all exponents are ≥ 0.

The degrees of the passes S, F and H are never tried out: these passes are not in the list of retested ones (`defect/defect.py:44`). So they rest on the contracts of `orbit/defect_program.py` and `orbit/polynomials.py` alone.

**Used by.** `defect/defect.py:456` (S), `defect/defect.py:459` (F, only on rings where the cut-off is not 0), `adjoint/second_model.py:211`.

**Open.** Nothing.

## `cell_suprema` (lines 68-125)

**Notation.** g = 0 for the slots 0-2, g = 1 for the slots 20-28. c_i(x) = q̂ for the slots 1, 2, 21-24, and c_i = 1 for the others. For a power e and n ≥ 0 let

Φ(t,x) = R^ρ · Σ_k mult_k·|w_k|ⁿ·( Σ_{i in g} c_i(x)·|A_{k,i,e}(t,x)|² )^{1/2}.

For g = 0 the inner root is |V_k|, the modulus of the coefficient of κ^e in mode k of W; for g = 1 it is the same for R∇W (formulas at `lp_program`).

**Assumes.**
- `cplan` is the plan of this cell, with the conclusions of `plan_suprema`. The grid stands on this cell, with any numbers N of nodes, or with a slab of its nodes in t. *Caller: `sweep`, `orbit/box.py:922`.*
- `slot_values` returns balls that enclose A_{k,i,e} at the exact Gauss nodes, for each key once; if κ is a ball (pass S), for every κ in it. *`orbit/box.py:80-89` puts together the results of `evaluate_batch`, `orbit/defect_program.py:358-406`; "once" is conclusion 3 of `plan_families`.*
- L0, r_c > 0. *Data check `data/read.py:239`.* The breaks increase from 0 to 1. *Test `orbit/cell_grid.py:95-100`, and they are a sorted set.*
- |j₁|, |j₂| ≤ 100; 10 ≤ L0 ≤ 100; 10 ≤ r_c ≤ 200. *Data checks `defect/ranges.py:80`, `defect/ranges.py:74-76`, run on all fields of the callers (`defect/ranges.py:296-303`).* So there are at most 201² = 40401 columns and |w| ≤ 200. Used only for rounding.
- In pass F the last cell in t is not shorter than 10⁻⁵. *Data check `defect/ranges.py:170` for the breaks of the parameters, which contain those of the fields (test `defect/defect.py:412-413`); clause `cutoffKnots`, `checks/side_conditions.py:636`, for the inner knots of the cut-off; the refinement leaves the last cell as it is (`orbit/polynomials.py:189`).* Used only for small numbers.
- Modulus, square and square root of an array on the card have a relative error below 10⁻¹⁰, apart from an absolute loss of at most η/2 in a square. *Specification: section 8, L1 (modulus, 5u+4u²) and L5 (one product, one root); source of PyTorch 2.9.1 with the CUDA table for `hypot`. For the certified run every modulus of line 107 was tested in the stages `defect` and `second_model` (`checks/functions/README.md`): the largest error was 2.23u.* For a modulus below 2⁻¹⁰²² L1 gives an absolute error of at most 2.5η; 2⁻¹⁰⁷⁰ is enough, since its effect on s is far below 10⁻¹⁴⁰.
- The maximum over two axes hands on "not a number". *Specification: section 8, L6; source of PyTorch 2.9.1.* For the maximum of two arrays (:124) PyTorch states it (section 5 there).
- The product with the vector of multiplicities satisfies (P). *`orbit/suprema.py:117` with `arith/fma_products.py:131-133`, switched on at `driver/stages.py:70-71`. That PyTorch forms the product at :117 with the operator that is replaced by `install`: section 8, L15; source of PyTorch 2.9.1.*
- `up_double` returns a double not below its argument, if this is 0 or at least 2⁻¹⁰²². *`orbit/torus.py:172-174`, which rests on float() of an Arb number (section 8, L3; source of python-flint 0.9.0). The size: at :92 the number is ≥ 1, at :94 ≥ u. At :88 the first factor is ≥ 1; the second is absent, or it is R at a node of a ring where the cut-off is not 0 (`defect/defect.py:459`), and that is ≥ 10⁻² (L0 ≥ 10; first break ≥ 10⁻³, `defect/ranges.py:170`; the first inner knot of the cut-off is a break, `checks/side_conditions.py:636`).*
- `acc` belongs to this grid and this kind of sweep. *Caller: a new dictionary at `defect/defect.py:420` and `adjoint/second_model.py:209`.* `kw` is 0 or (0,1). *Callers `defect/defect.py:457`, `defect/defect.py:460`, `adjoint/second_model.py:213`.*

**Concludes.** *Dry run:* it returns None; only the list of tables to be computed grows. *Otherwise* it returns an empty list (no sums), and changes two things.
1. `acc`: for each (g, e) with a slot on this cell and each n in `kw`, the array under (g, e, n) with the axes ring, x-interval, field. A new array is 0 everywhere. **Only the entries of this cell are changed.** So cells of other parts stay 0; `join_parts` needs this.
2. *The bound.* When all slabs of the cell are done, let s be an entry of this cell. Either s is not finite, or for all (t,x) in the closed cell and each fixed κ of the ball

   **s ≥ Φ(t,x)** if ρ = 0 and n = 0 (pass S, second model), or if Φ(t,x) ≥ 10⁻¹²⁰; otherwise **s ≥ Φ(t,x) − 10⁻¹³⁰**.

   So s bounds R^ρ times the modulus of this part of W, or of R∇W, at every time and every angle.
3. s ≥ RN(10⁻¹⁴⁰), the double of the source (below 10⁻¹⁴⁰ by less than one part in 10¹⁵), or s is not a number. If (g, e) has no slot on a cell, nothing is written there, and Φ = 0.
4. An infinite s becomes "not a number", and this stays so in later slabs. A value that is not finite is refused by `orbit/box.py:1164` or `adjoint/second_model.py:219`.
5. The grid remembers the factors of the nodes in t for this ring.

If a test fails (:91), there is no result.

*The loss in pass F is harmless.* The bounds far_sup and far_gradL3 are sums of at most four terms (`defect/defect.py:222-224`), with |κ| ≤ 1 (tests `defect/defect.py:118`, `defect/ranges.py:162`). Each bound is 0 or at least 10⁻¹⁰⁰ (*test `defect/ranges.py:151-158`, called at `defect/ranges.py:315`*). By 3 it is 0 only if κ is exactly 0, and then 0 is right. Otherwise the sum before the division by R_m ≥ 10⁻² is above 10⁻¹⁰³. The unused part of the reserve below, more than 7·10⁻¹⁰ of the sum, is far larger than 4·10⁻¹³⁰.

**Computes.** The exact object is the supremum of Φ over the cell.
- d_min = the smallest d on the cell. d is convex with its minimum at t* = r_c²/(L0²+r_c²). If Arb cannot decide on which side of t* the cell lies, d(t*) is taken, which is not larger.
- For each node t_ν: f_ν ≥ (d(t_ν)/d_min)^P·R_ν^ρ, a double.
- δ_t, δ_x = degree times covering radius for each axis. *Test: both are < 1.5; an undecided comparison fails.* Then z ≥ 1/(cos δ_t·cos δ_x), and Q ≥ 1 − x_a², doubles.
- At each node, for each field and key: b = |h|+|l|+r for each slot, S_k = Σ_i b_i²·(Q or 1) over the slots of g, rounded.
- s = max over the nodes of RN(RN(Σ_k √S_k·mult_k|w_k|ⁿ)·f_ν), times RN(z·RN(1+10⁻⁹)), plus 10⁻¹⁴⁰; then the maximum with the old entry.

**Why.** Fix a point (t₀,x₀) and put C_i = Q or 1, so C_i ≥ c_i on the cell. There are fixed complex numbers a_{k,i} with Σ_i|a_{k,i}|²/C_i ≤ (mult_k|w_k|ⁿ)² such that T(t,x) = Re Σ a_{k,i}·R^ρ(d/d_min)^P A_{k,i} satisfies T(t₀,x₀) ≥ Φ(t₀,x₀), because d ≥ d_min. T is a real polynomial with the degrees of the plan. At a node |T| is at most the exact value of the number that the program forms there (Cauchy-Schwarz).
*From nodes to the cell.* Put t = a+(b−a)(1+cos θ)/2. A real trigonometric polynomial of degree n that has its largest modulus M at θ₀ satisfies |T(θ)| ≥ M·cos(n(θ−θ₀)) for n|θ−θ₀| ≤ π/2 (a lemma of M. Riesz; T. Erdélyi, arXiv:2001.08151, Lemma 3.6). Some node is within the covering radius. Do this first in t, then in x at the node just found; 1.5 < π/2.
*Rounding.* The root S_k^{1/2} loses less than 20u; the product with at most 40401 columns 40401u; four more operations 4u. This is below 5·10⁻¹², against the reserve 10⁻⁹. Even errors of 10⁻¹⁰ in modulus, square and root are paid.
*Small numbers.* A group has at most nine slots, each square with two products: S_k loses at most 9η, its root at most 3√η < 6.7·10⁻¹⁶². Multiply by Σ mult_k ≤ 80802, by (d/d_min)^P ≤ 401³ (P ≤ 3 for one slot, `orbit/defect_program.py:39-52`) and by z < 201. For ρ = n = 0 this is below 8·10⁻¹⁴⁷, and the summand 10⁻¹⁴⁰ pays it. In pass F there are the factors |w| ≤ 200 and R ≤ 6·10¹³ too, so the loss is below 10⁻¹³⁰. (R: the last node has 1−t ≥ 10⁻⁵/(2N+1)² with N ≤ 1200 nodes; one slot has a degree of at most 221 by `defect/ranges.py:51, 86` and a cut-off of degree at most 50.)

**Used by.** `defect/defect.py:457`, `defect/defect.py:460`; `adjoint/second_model.py:213`.

**Open.** Nothing.

## `lp_program` (lines 129-147)

Exact; it builds a formula and one compiled kernel, and remembers both for each argument. For a sorted list of slots and `two` = 0 or 1 the formula is

G = R⁻²·Σ_i Σ_{c ≤ two} c_i·V_{i,c}², with c_i = q̂ for the slots 21-24 and 1 for 20, 25-28.

The kernel has the two results G·w₂ and G²·w₄, with symbols for V_{i,c}, q̂, R, w₂, w₄. It uses 1/R², so R must not be 0; at a Gauss node R > 0. *Why these weights:* with components (u_R, √q̂·u_θ, √q̂·u_φ), D = R d/dR and ′ = d/dx, the nine components of R∇W are Du_R; √q̂·Du_θ; √q̂·Du_φ; −√q̂(u_R′+u_θ); √q̂(ik·u_R/q̂ − u_φ); xu_θ+u_R−q̂u_θ′; xu_φ−q̂u_φ′; ik·u_θ−xu_φ; ik·u_φ+u_R+xu_θ. The slots 20-28 are these, without the signs and the factors √q̂ (`orbit/defect_program.py:184-195`). A slot that is formally 0 is missing in the list. So **G = |∇W|²** if V_{i,0} are the values of W and `two` = 0. *Assumption:* the list is not empty. *Callers :157 and :218: a plan exists only with a slot (:153).* The contract of the kernel is `FusedKernel.run` (`arith/balls.py:634-674`). Both results come from a product of two real balls; `l3_bounds` uses this through `cell_lp`.

**Open.** Nothing.

## `plan_lp` (lines 150-165)

Exact, whole numbers. For the list of fields and the kind "G" it returns None only if no slot 20-28 is left; then ∇W = 0 on the cell for all fields. Pass H also demands a plan on every cell (`defect/defect.py:367-384`). Otherwise the plan holds: the sorted slots; d, a valid degree tuple for G of `lp_program`, by `count_degree`; 2d, valid for G²; numbers of nodes that are long enough for both, since N = ⌊need/2⌋ rounded up beyond need/2 gives 2N−1 ≥ need (`orbit/box.py:198-201`, tested again at `orbit/cell_grid.py:284-287`). *Assumptions:* the contract of `plan_families`; `count_degree` gives a valid tuple for a formula (*`orbit/polynomials.py:109-137`, concluded on its page*); no power of κ is left (*test :155; here κ is absent or a ball, `defect/defect.py:453`*). A cell on which the weight would be singular is refused (`orbit/cell_grid.py:267-273`). The tuple is the same for `two` = 1, since both samples have the same degrees. The cost and the size of a row only steer the work. *Caller:* `defect/defect.py:453`.

**Open.** Nothing.

## `cell_lp` (lines 168-240)

**Notation.** The keys of a cell fall into *families*: l = 0 if j₂ = 0; l = −1 if j₁ = 0 and j₂ ≠ 0; l = |j₂| ≥ 1 otherwise. H_l is the part of W with the keys of family l, so W = Σ_l H_l. Define a function G_l ≥ 0 of (t, x) and **one** angle:
- G₀ = |∇H₀|² (it depends on α₁ only), G₋₁ = |∇H₋₁|² (α₂ only);
- for l ≥ 1: G_l(α₁) = |a|²+|b|², where a and b are the values of ∇H_l at lα₂ = 0 and at lα₂ = π/2.

For p = 2, 4 let I_{p,l} = ∫_cell mean(G_l^{p/2}) R² dR dx, with the mean over the one angle.

**Assumes.**
- `cplan` is the plan of this cell from `plan_lp`; the grid stands on this cell with the planned nodes, or with a slab of them. *Caller: `sweep`, `orbit/box.py:922`.*
- `slot_values` as in `cell_suprema`, for every κ of the ball. *`orbit/defect_program.py:358-406`.*
- w₂, w₄ enclose weights W⁺ ≥ 0 with ΣW⁺F ≥ ∫F R² dR dx for each F ≥ 0 with the tuple d or 2d. It is used for F = G_l and F = G_l², which are ≥ 0. *`orbit/cell_grid.py:280-300`, conclusion 1 of `CellGrid.weights`, from the weights on the page of `orbit/tables.py`. The option for signed weights is off here.*
- `node_symbols` encloses q̂ and R > 0 at the nodes. *`orbit/box.py:97-104`.*
- `torus_matrix` encloses mult_k·e^{−ik·α} at the angles α₁ = 2πs₁/N₁, α₂ = 2πs₂/N₂; row s₁n₂+s₂. *`orbit/torus.py:51-68`, conclusions 1 and 2 of `torus_matrix`.*
- `IntegerOperand`, `ball_product`, `FusedKernel.run`, `upper_end` keep their contracts. The two rows of a product have the same length, the number of keys of the family. *By construction, :215 and :228.* `ball_product` asks its callers for this.
- float() of an Arb number, in `roots_of_unity`, and `clamp`, in `upper_end` (`orbit/box.py:302-305`), do what these contracts need. *Specification: section 8, L3 and L6, by sources.*
- No bit is set in the fault word. *Tests later: `sweep` reads the word after each slab (`orbit/box.py:926` with `orbit/torus.py:145`), and `l3_bounds` reads it at :246.*
- Sums of an array have at most as many roundings per term as terms; an array divided by a whole number is rounded at most twice. *Specification: `Audit/Common/Assumptions.md`, section 5 (sums) and section 8, L5 (quotient); source of PyTorch 2.9.1.*
- For the count of roundings: |j| ≤ 100, degrees of bases ≤ 48, exponents ≤ 4. *Data checks `defect/ranges.py:51, 80, 86`.* A cut-off of degree at most 50. *Hand count from the test `defect/ranges.py:238` on the grid of the stage `norms`.* *Fact of the certified run:* the degree is 5 (`orbit/fields/force_01/index.json`, `chi_m`; `LIMITS.md`, row 39).

**Concludes.** *Dry run:* it returns None; only the list of tables grows. *Otherwise* it returns an empty list and changes `acc` under (p, l), p = 2, 4, for each family l of the cell. A new array is 0 everywhere, and only the entries of this cell grow. When all slabs of the cell are done:
1. For each field and each fixed κ of the ball: `acc`(p,l) is not finite, or **`acc`(p,l) ≥ (1−1.81·10⁷u)·I_{p,l}**. No loss of small numbers has to be added.
2. `acc`(p,l) ≥ 2⁻¹⁰⁰², or it is not finite. A family that the cell does not have stays 0, and then H_l = 0 there.
3. For p = 2, 4, at every time: ∫ over the cell, its mirror image x → −x and the azimuth of |∇H_l|^p R² dR dx dφ ≤ 4π·I_{p,l}.
4. A ball without finite radius makes `acc` not finite; `l3_bounds` then stops.

The sizes `bits` = 40 and `mem` = 4·10⁹ change sharpness and memory only.

**Computes.** Sample numbers for a family with largest |j₁| = k₁, |j₂| = k₂: l = 0: 4k₁+1 values of α₁; l = −1: 4k₂+1 values of α₂; l ≥ 1: 4k₁+1 values of α₁, and s₂ = 0, 1 with N₂ = 4l, that is lα₂ = 0, π/2.
- A = the balls of the slots, exact 0 for a slot that a group of keys does not have.
- V = Re Σ_k A_k·mult_k·e^{ik·α}, a real ball for each slot, field, node and sample (product of integers with 40 bits).
- The kernel of `lp_program`: balls for W⁺·G_l and W⁺·G_l².
- For each piece of the nodes: the sum of the upper ends over nodes and samples, divided by the number of values of the one angle, added to `acc`.

**Why.** *Quadrature.* G_l has the degree tuple d, with coefficients that depend on the angle. As a trigonometric polynomial it has degree ≤ 2k, and G_l² has ≤ 4k < 4k+1, so the mean over the samples is exact.
*3.* For l ≥ 1, ∇H_l = a·cos lα₂ + b·sin lα₂, so |∇H_l|² ≤ G_l(α₁) for every α₂. At fixed time and radius each of α₁, α₂ runs through full periods as φ goes around, and κ or the mirror image only shift or exchange them. The two half spaces and the azimuth give 2·2π.
*No small loss.* Each sample is the result of a product of two balls, so its radius is ≥ 2⁻¹⁰⁰⁰ or not finite (`product_radius`, `arith/kernels/balls.cuh:118-123`). Let x ≥ 0 be the exact sample. By conclusion 2 of `upper_end` (page of `orbit/box.py`) the number v that is added is ≥ (1+4u)x, and v is at least the radius, so ≥ 2⁻¹⁰⁰⁰. The sum over the samples of a node, divided by their number, is then ≥ 2⁻¹⁰⁰⁰ up to rounding. All numbers that occur have all their digits, so only relative errors occur.
*Count.* At most 340·132 nodes and 401 samples: fewer than 1.81·10⁷ roundings for each term. (In t one slot has degree ≤ 48 + 2·52 = 152: a basis function and twice K+κχ over d. Bringing different exponents to common ones adds at most 8. Four slots and the interpolated weight then need at most 672. In x one slot needs at most 56, all together at most 260.)

**Used by.** `defect/defect.py:454`.

**In Lean.** One step: `cell_lp.contract` (`suprema.lean`). `SupremaL3Sums.lean` composes it. `cell_lp.slabs`: the steps over the slabs of one cell, with the factor 1−1.81·10⁷u (it assumes Σ over the slabs of (terms of the slab + 2) ≤ 1.81·10⁷). `cell_lp.sums`: conclusions 1 and 2 from the steps, the mean over the samples (`cell_lp.mean_exact` gives it for a trigonometric polynomial) and the weight rule, which gives the hypotheses `sums` of `l3_bounds`. `cell_lp.azimuth`: conclusion 3 at one time and radius, for the bound of |∇H_l|^p by G_l^{p/2} at the angle c+kφ, k ≠ 0; `second_angle` is the inequality for l ≥ 1. `cell_lp.space` (`SupremaL3Space.lean`): conclusion 3 as one integral over the cell with R² dR dx, its mirror image and the azimuth, in the form that `l3_bounds` takes; it assumes the bound of |∇H_l|^p at each point, and that G_l^{p/2} is continuous and periodic in the angle and its mean integrable on the cell. By hand: that the sample entries are W⁺·G of the field (the kernel and `ball_product`), and that the angle of the family is c+kφ with k ≠ 0 at each point of the cell and of its mirror image. The first is a reading of the kernel and of the arrays against the formula of `lp_program`; one theorem of moderate length does not do it.

**Open.** Nothing.

## `l3_bounds` (lines 243-255)

**Assumes.**
- `acc` holds, for one part of the cells, the sums of `cell_lp`, for all families of each cell. *Caller: `defect/defect.py:474-475`, after `sweep`.* It is not empty. *Caller: the condition in `defect/defect.py:475`; otherwise the function is not called.*
- All kernels of the pass are started before, on the same stream. *Caller: `sweep` is finished, `defect/defect.py:464-475`.*
- The powers ½ and ¼ of an array on the card have a relative error below 2·10⁻⁹. *Specification: section 8, L5 (root rounded once, other powers 5.1u); source of PyTorch 2.9.1 with the CUDA table for `pow`.*
- At most 102 families. *|j₂| ≤ 100, `defect/ranges.py:80`.*

**Concludes.** Outputs: two arrays with the axes ring, x-interval, field. The fault word is read; if it is not 0, it is cleared and the call stops.
1. If the call returns, no kernel reported a fault (*test :246, `raise_if_fault`*), and all entries of the first array o are finite (*test :254; "not a number" fails*).
2. **For each cell of the part, each field Wᵢ, every time and each fixed κ of the ball: ∫ |∇Wᵢ|³ over the cell, its mirror image and the azimuth is ≤ 4π·o.** There is no additional loss from small numbers, and no size of the data is assumed for this.
3. o = 0 at the cells that are not in this part; `join_parts` needs this. For a cell of the part with a plan o ≥ 2⁻¹⁰⁰³.
4. The second array is an upper bound of (1−10⁻⁸)·Σ_l I_{2,l}^{1/2}. It is stored under "L2", and nobody reads it.

**Computes.** a₂ = Σ_l `acc`(2,l)^{1/2}, a₄ = Σ_l `acc`(4,l)^{1/4}, o = a₂·a₄·a₄·(1+10⁻⁸), all rounded.

**Why.** Let N_p(l) be the L^p norm of ∇H_l over this region. Then ‖∇W‖₃ ≤ Σ_l N₃(l), N₃(l) ≤ N₂(l)^{1/3}N₄(l)^{2/3}, and by Hölder's inequality for the sum (Σ_l N₃(l))³ ≤ (Σ_l N₂(l))·(Σ_l N₄(l))². By conclusion 3 of `cell_lp`, N_p(l) ≤ (4πI_{p,l})^{1/p}; the powers of 4π add up to 1.
*Rounding.* The error 1.81·10⁷u of `acc` enters with ½ + 2·¼ = 1. Each of the three roots (one power ½, and the power ¼ twice) loses at most 2·10⁻⁹, together 6·10⁻⁹. Two sums of at most 102 terms (the second counts twice) and the products add fewer than 400u. With the 2.01·10⁻⁹ of `acc` this is below 8.1·10⁻⁹, and the reserve is 10⁻⁸.
*Small numbers.* `acc` ≥ 2⁻¹⁰⁰² gives a₂ ≥ 2⁻⁵⁰¹, a₄ ≥ 2⁻²⁵¹ up to rounding, so all products are above 2⁻¹⁰²².

**Used by.** `defect/defect.py:475`. The numbers o are added over all cells at `defect/defect.py:220-221`.

**In Lean.** `l3_bounds.contract` (`SupremaL3.lean`; the definitions and the statement are in `SupremaL3Defs.lean`) has lines 248-253 and the test of line 254, for one cell and one field, and the inequality of Hölder. If there is a result: o is finite, o bounds (Σ√I₂)·(Σ∜I₄)² and the integral of conclusion 2, o is 0 if the cell has no family and ≥ 2⁻¹⁰⁰³ otherwise, and the second array is as in conclusion 4. It assumes at most 102 families, that each sum is ≥ 0, +∞ or not a number, and roots that are not too small by more than 2·10⁻⁹. It also assumes conclusions 1 to 3 of `cell_lp`; `SupremaL3Sums.lean` gives 1 and 2 and one step of 3 (see "In Lean" under `cell_lp`). Not in Lean: the fault word (conclusion 1 but for the finiteness), the loops over cells and fields, and |∇W| ≤ Σ_l |∇H_l|. `l3_bounds.exists_result` shows that there is a result if there are at most 102 families and all sums are finite, not negative and at most 2⁹⁰⁰.

**Open.** Nothing.

## Other functions

| function, lines | class | what it is |
|---|---|---|
| `cell_suprema.d` 81-82 | part of `cell_suprema` | encloses d(t) |
| `lp_program.symbol` 133-134 | part of `lp_program` | an empty place for a real ball |
| `lp_program.real` 143-144 | part of `lp_program` | marks a result as real; the ball is not changed |
| `cell_lp.lift` 185-186 | part of `cell_lp` | puts an axis of length 1 in front |
| `l3_bounds.root_sum` 248-249 | part of `l3_bounds` | Σ_l `acc`(p,l)^{1/p}, rounded |
