# adjoint/second_model.py

W₀ is the centre, that is the computed velocity field (data name `state`). W^s is the second model, a simpler field with the same symmetry (data name `surrogate`). Let d = W₀ − W^s. This file bounds d from above: ‖∇d‖₂, ‖Δd‖₂ and the supremum of |d|, each at every time.
The integrals are Gauss sums over the cells of a grid in t = R/(R+L0) and x. The supremum comes from values at Gauss nodes and from an inequality between the three norms.
`adjoint/second_model_stage.py:18-19` stores eight decimal numbers. `final.py:546-549` reads two of them, `d_grad` and `d_0`. They enter ε = L₁·d_grad + d_0/√w₀, the size of the error made when the centre is replaced by the second model.

**Notation.** A line number without a file belongs to the file named last before it in the same item, or else to this file. u = 2⁻⁵³, η = 2⁻¹⁰⁷⁴, RN is rounding to nearest. "Encloses" is the word of `Common/Words.md`, section 2. "L1" to "L15" and "N7" are the entries of `Common/Assumptions.md`, section 8.

**Fields.** R > 0 is the radius, x in [0,1] the cosine of the polar angle, q = 1−x², dμ = R² dR dx. A field is a real sum of modes: F = Σ mult(k)·Re(F_k(R,x)·e^{i(k₁a₁+k₂a₂)}) over a finite set of *keys* k = (k₁,k₂), with mult(0) = 1 and mult(k) = 2 otherwise. All keys have k₁+k₂ ≥ 0, and no two keys are k and −k. The angles a₁, a₂ depend on time, on the azimuth and on R (the phase function Θ of the page `orbit/defect_program.md`). An x < 0 is the mirror image; there the key (k₁,k₂) has the modulus of (k₂,k₁).

**Slots.** For each key k the program computes components c_s of d, without the factor e^{i(k₁a₁+k₂a₂)}. This factor has modulus 1, but its derivatives in R are included in the c_s. Slots 0, 1, 2 are d itself. Slots 3, 4, 5 are R·curl d. Slots 15, 16, 17 are curl curl d. In each group of three the first is the radial component, the other two are divided by the sine of the polar angle. So the squared length of a mode is |c₀|² + q(|c₁|²+|c₂|²), and likewise for the other groups. This file always takes κ = 0: no cut-off is passed on, and the exponent of growth is not moved.

There is **no range monitor** in this stage.

## `difference` (lines 47-65)

This function computes no rounded number. It is written like a contract function, because it changes one of its arguments.

**Assumes.**
- Both fields have the same m, β, L0, r_c. *Test: :53. No constant is "not a number" here: `data/read.py:239` for L0 and r_c, `data/format.py:96` for all, in the stage `format`, which runs before.* The stage `format` demands only the same m of the second model (`data/format.py:157-159`), so this test is needed.
- In each family of coefficients the fourth entry of the list `host` (index 3) holds the values, and nothing else in the family has the sign. *Caller: `ScalarFamily.from_entry`, conclusion 1, on the page `orbit/families.md`.*
- No coefficients of the second model are on the card yet. Otherwise the copy there would keep the old sign. *Caller: `adjoint/second_model_stage.py:17` makes the field new; by `from_entry`, conclusion 5, nothing of it is on the card then, and by `t_stripe` a family is copied at its first use (page `orbit/families.md`). `difference` reads no cell.*
- A mark at the end of the description of a radial space changes no value. *Caller: `orbit/bases.py:51-83` and :195-211, `orbit/tables.py:94-101`, `orbit/cell_grid.py:87-92` read only the first entries of the description. The test for length 5 at `orbit/bases.py:41-43` is used in `bounds/traced_modes.py` only, which is not called here.*
- Coefficients of families with the same scalar and different spaces are added when d is evaluated. *Caller: `orbit/defect_program.py:102-126`; the section `DefectFormulas.jets` says so.*

**Concludes.** Outputs: a new dictionary with two entries, and the changed second model.
1. The result is the field d = W₀ − W^s, exactly, without the pressure. Its families are those of W₀ and those of W^s with the opposite sign. It has the common m, β, L0, r_c and carries no cut-off.
2. No family is lost. Each family of W^s gets a mark in its radial space, which no family of W₀ has. So two families with the same description stay separate.
3. *Changed argument.* The families of `second` keep the new sign and the new description. A second call with the same object would give W₀ + W^s. The families of W₀ are shared with the result, not copied.

**Computes.** −v for each coefficient v; this is exact.

**Why.** The two fields have the same phase functions, since these depend on m, β, L0, r_c only. So modes with the same key can be subtracted amplitude by amplitude. The rest is reading.

**Used by.** `second_model_distance` (:168), once. A function with the same name in `count/conformity_geometry.py:335` is another one.

**Open.** Nothing.

## `_integrand_degree` (lines 80-93)

This function computes with whole numbers only. It decides how many nodes the Gauss rules have, and no line of this stage compares with a longer rule. So it is written like a contract function.

**Words.** Let D(t) = L0²t² + r_c²(1−t)². A tuple (n_t, p_t, p_s, p_d, n_x, p_y, p_v) is *valid* for g on a cell if g = P(t,x)·t^{p_t}(1−t)^{p_s}D(t)^{−p_d}(1−x)^{p_y}(1+x)^{p_v} with a polynomial P of degree at most n_t in t and n_x in x.

**Assumes.**
- `slot_deg` has, for each slot that is not formally zero on the cell, a tuple that is valid for this slot and every key. *Caller: `_plan` (:101) from `orbit/box.py:59-77` (`plan_families`, conclusion 2), with `orbit/defect_program.py:239-265` (`slot_degrees`).*
- There is one entry for each slot, with no power of κ. *Caller: `_plan` (:98) plans without κ; `orbit/defect_program.py:87-88`.*
- `first_slot` is 3 or 15. *Caller: :101-102.*
- The table of the leaves has valid tuples for q = (1−x)(1+x) and for R = L0·t/(1−t), up to a constant factor: (0,0,0,0,0,1,1) and (0,1,−1,0,0,0,0). *Read at `orbit/defect_program.py:41-42`.*
- `join_degrees` gives a tuple that is valid for g₁+g₂, if its arguments are valid for g₁ and g₂. *Caller: `orbit/polynomials.py:88-103`; that section concludes it.*

**Concludes.** One output, a tuple; nothing is changed. For each key k it is valid for
- G₃ = R⁻²·(|c₃|² + q(|c₄|²+|c₅|²)), if `first_slot` = 3,
- G₁₅ = |c₁₅|² + q(|c₁₆|²+|c₁₇|²), if `first_slot` = 15.

If none of the three slots is present, there is no result (test :92). If only one or two are missing, they are formally zero on the cell and add nothing.

**Computes.** For each slot s of the group with tuple e_s: 2e_s, plus the tuple of q if s is not the first slot, minus twice the tuple of R if `first_slot` = 3. Then the common tuple of these.

**Why.** If c = P·w with a real factor w, then |c|² = P·P̄·w², and P·P̄ is a polynomial of at most twice the degree. The tuple of a product is the sum of the tuples, and dividing by R² subtracts twice the tuple of R. The sum of the three terms is `join_degrees`.

**Used by.** `_plan` (:101).

**Open.** Nothing.

## `_plan` (lines 96-107)

Whole numbers and formal polynomials only. Its doubt is not small, because no line of this stage repeats a cell with a longer rule. So it is written like a contract function.

**Assumes.**
- `grid` stands at a cell (i, j), and the keys are numbered. *Caller: `orbit/box.py:886-889` inside `sweep`.*
- The plan of the slots of d is right: which scalars are active on the cell, and a valid degree tuple for each slot. *Caller: `orbit/box.py:59-77` (`plan_families`, conclusion 2), `orbit/defect_program.py:285-355` (`cell_batches`, conclusion 1), :239-265 (`slot_degrees`).*
- For a valid tuple of G ≥ 0 the function `weight_rule` gives the polynomial degree that a Gauss rule for ∫G dμ must integrate exactly, and it stops if G has a pole on the closed cell. *Caller: `orbit/cell_grid.py:256-278`; that section concludes it.*

**Concludes.** The output is a dictionary or nothing (`None`). Side effects are entries in caches only.
1. *None* is returned only if no scalar of d is active on the cell, or if all slots are formally zero. Then d = 0 on the cell.
2. `deg` has for 3 and for 15 a tuple that is valid for G₃ and G₁₅, for every key.
3. `nodes` = (N₁, N₂) with 2N−1 at least the needed degree of both integrands, in t and in x. This is tested once more when the weights are formed (`orbit/cell_grid.py:284-287`).
4. `fam` is the plan of the slots. `row_bytes` is a positive estimate of memory; it changes only how the nodes of a cell are divided (`orbit/box.py:920`). `torus` and `cost` have no effect here: there is one part only, and no cell is repeated.

If the three slots of G₃ or of G₁₅ are all missing on a cell where d has another slot, there is no result (:92).

**Computes.** The slots are d, R·curl d and curl curl d, planned with κ = 0. For each axis let v be the larger of the two needed degrees. Then N = 4·⌊(⌊v/2⌋+4)/4⌋. This gives N ≥ ⌊v/2⌋+1, so 2N−1 ≥ v.

**Why.** By `_integrand_degree` and the formula for N.
*Remark:* `sweep` can compute cells again with a longer rule (`orbit/box.py:930-953`), but only with its option `chk`, and this stage leaves it at 0. A degree that is too small would not be noticed. So conclusions 2 and 3 rest entirely on the pages of `orbit/defect_program.py` and `orbit/polynomials.py`.

**Used by.** `second_model_distance` (:171), handed to `sweep`, which calls it for each cell (`orbit/box.py:888-889`).

**Open.** Nothing.

## `_cell` (lines 110-145)

**Assumes.**
- `cell_layout` is the plan of this cell; `grid` stands at this cell with the planned nodes, or with a block of consecutive radial nodes. The blocks of a cell cover each node once. *Caller: `orbit/box.py:905-906` (dry run), :918-922.*
- For each slot, `slot_values` gives pieces (first place, balls). The balls enclose c_s at each node of the block and for each key of the piece; the place counts in the list `vel_keys`. *Caller: `orbit/box.py:80-89` hands on the balls of `orbit/defect_program.py:358-406` (`evaluate_batch`, conclusion 2) unchanged.*
- The keys of a piece are different, and no key stands in two pieces of one slot. *Caller: a piece belongs to one batch. The places come from `nonzero` (`orbit/defect_program.py:347`), so they are different. There is one batch for the scalars of type 1 and one for type 0 (:318-323), and the type is 1 exactly if k₁+k₂ ≠ 0 (`data/read.py:388`).* This matters. A key in two pieces would give |a|²+|b|² in place of |a+b|², and a key twice in one piece would lose a summand in line 142 of this file.
- For G ≥ 0 with the planned tuple: Σ_n W(n)G(n) ≥ ∫G dμ over the cell, with exact numbers W(n) > 0 that the weight balls enclose. It is used for G₃ and G₁₅, which are sums of squares with factors ≥ 0. *Caller: `orbit/cell_grid.py:280-300`, called in line 113 of this file with `signed` = 0. Then the tables hold a majorant of the factors that are not polynomials (`orbit/tables.py:271-275`, :311-315). It is conclusion 1 of `CellGrid.weights` (page `orbit/cell_grid.md`).*
- The balls for q and R at the nodes enclose. *Caller: `orbit/box.py:97-104`, `orbit/cell_grid.py:208-249`.*
- The kernel gives balls that enclose the values of its formula. *Caller: `FusedKernel.run`, `arith/balls.py:634-674`; the formula is `_square_program`. The slots are complex numbers, as the symbol for them demands (`orbit/defect_program.py:227-228`).*
- `upper_end` of a ball that encloses X ≥ 0 is not finite, or it is ≥ X. *Caller: `orbit/box.py:302-305`, conclusion 1 of its section.*
- `on_card` brings the list of places to the card without change. *Caller: `orbit/cell_grid.py:27-29`; the copy does not wait and rests on documents: L12.*
- *Global switch.* `keep_low_parts` (`arith/balls.py:45-53`) is on (`adjoint/adjoint_stage.py:27`, called at `adjoint/second_model_stage.py:14`). It changes the text of the kernels; the balls enclose with and without it.
- A sum of n doubles on the card is a sum in some order. *Specification: `Common/Assumptions.md`, section 5.*
- A cell has at most 504 nodes in each direction. *Data check: `defect/ranges.py:51` (degree of a basis at most 48) and :86 (exponents at most 4 and 2), for both fields (:298-303). A term of a slot is one basis function times at most a dozen factors of degree at most 3. A crude count gives a needed degree below 1000 for the squares. A separate count by script, with the formulas and rules of the page `orbit/defect_program.md`, gives at most 148 in t and 132 in x, so at most 76 and 68 nodes.*
- `cell_sums` is empty before the sweep. *Caller: :169.*
- The slots are 0-5 and 15-17. *Caller: the plan is made with the kind `RA` (line 98 of this file), for which `orbit/defect_program.py:176-180, 207-208` gives these slots.*

**Concludes.** The returned value is an empty list, or `None` in the dry run; so the sums that `sweep` collects are empty. The result is in `cell_sums`: two arrays (cells in t, cells in x, keys), for the groups 3 and 15, and the list of all keys. **Dry run:** `cell_sums` is not touched; the grid notes which tables are needed. In the real run the grid also stores tables and balls.

**Real run.** Let I₃(k) and I₁₅(k) be the integrals of G₃ and G₁₅ over this cell for the key k. After all blocks of the cell are done, for f = 3 and 15:
1. If the entry e of cell, key and group f is finite, then e ≥ 0 and I_f(k) ≤ (1 + 2·10⁻¹⁰)·e. There is no absolute loss for small numbers.
2. If a radius or a word that enters is not finite, then the entry is not finite, or it is still a bound. The test in line 195 refuses every entry that is not finite.
3. Keys without a value on the cell, and cells without a plan, keep the entry 0. There the exact integral is 0.
4. Entries of other cells do not change. The array of a group is made at its first use, for all cells and keys.

**Computes.** For each block of nodes, each slot s of 3, 4, 5, 15, 16, 17 and each key k:
- the ball w(n) of W(n), times q(n) if s is not the first slot of its group;
- a ball of ((Re c_s)² + (Im c_s)²)·w(n), times R(n)⁻² for the group 3;
- its upper end, summed over the nodes in double precision and added to the entry.

Slots 0, 1, 2 are not used here.

**Why.** The balls enclose also when numbers are very small. So each upper end is at least the exact term W(n)·(one summand of G_f)(n), and the sum of all exact terms is ≥ I_f(k). A summand passes through fewer than 504² + 3·504 < 10⁶ rounded additions, since there are at most 504 blocks. Additions of doubles ≥ 0 lose at most the factor 1−u each and nothing below 2⁻¹⁰²². And 10⁶u < 1.2·10⁻¹⁰.

**In Lean.** `_cell.contract` (`second_model.lean`) is about all calls for one cell together. A dry run leaves `cell_sums` as it is. Conclusion 1 and the first sentences of 2 and of 4 hold, and a key that no piece of the group f has keeps 0 and has I_f(k) ≤ 0. It takes for the ball of a slot the formula of `_square_program` in the written order. The kernel sorts the two operands of each addition and multiplication (`arith/balls.py:561-562`); `_cell.contract_any_order` (`Audit/Common/SecondModelOrder.lean`) has the same conclusion for every ball that the kernel can compute with the operands in either order. Assumed, with the suppliers under Assumes: the balls of W, q, R and of the slots 3-5 and 15-17 enclose, and W, q ≥ 0; the slots are among 0-5 and 15-17; the keys of a piece are different, and in a block no key stands in two pieces of one slot; at most 504 blocks of at most 504² nodes each; the entries of the cell are 0 before; I_f(k) is at most the sum of the exact terms over the nodes (the quadrature, from `CellGrid.weights`). Not in Lean: the quadrature, `slot_values`, the launch of the kernel, and that the tree which `FusedKernel` builds is one with `BallExpr.Reordered` (read from the program).

**Used by.** `second_model_distance` (:172), handed to `sweep`, which calls it at `orbit/box.py:906` and :922.

**Open.** Nothing.

## `_upper_decimal` (lines 152-154)

**Assumes.**
- The upper end U of the Arb ball x is 0 or ≥ 2⁻¹⁰²². *Caller: `second_model_distance` (:228-235); its section shows U > 10⁻²⁰⁰ in all eight calls; for `eps` and `eps_half` this needs w₀ ≤ 10¹⁰⁰, and nobody reads these two.* For U < 0 the result would be too small, because the factor 1+10⁻¹⁴ then moves it down.
- The method `upper` gives an exact number that is not below any point of the ball, and the conversion to a double has a relative error of at most 2⁻⁵². *Specification: L3; documents of python-flint for `upper`, its source 0.9.0 and documents of FLINT for the conversion.* An error of 40u in the conversion would still be harmless, since the factor is 1+90u.
- Python writes a double with 18 digits, correctly rounded. *Specification: N7, by a document of Python. An error of 40u would be harmless.*

**Concludes.** One output, a text; nothing is changed. If the text is a number T, then T ≥ y for each y in the ball x. If U, or the product with 1+10⁻¹⁴, is infinite or not a number, the text is "inf" or "nan". Its only reader then stops with an error: `adjoint/second_model_stage.py:19` turns the text into an exact fraction.

**Computes.** T = the decimal with 18 digits nearest to RN(Û·RN(1+10⁻¹⁴)), where Û is U as a double.

**Why.** RN(1+10⁻¹⁴) = 1+90u. Before the decimal the value is at least U(1−2u)(1+90u)(1−u) ≥ U(1+86u). The decimal loses relatively at most 5·10⁻¹⁸ < u/20. So T ≥ U.

**In Lean.** `_upper_decimal.contract` (`second_model.lean`): if the text is a number T, then T is not below any number of the ball, and it is the text of a finite product with a finite double of U. So a double or a product that is not finite gives no number. Assumed: U = 0 or U ≥ 2⁻¹⁰²². Lean takes U at 300 bits, its double with a relative error of at most 2u, or η near 0 (L3), and the text with 5·10⁻¹⁸ (N7). Balls that are not finite are not modelled.

**Used by.** `second_model_distance` (:228-235).

**Open.** Nothing.

## `second_model_distance` (lines 157-235)

**Assumes.**
- `base_state` and `second` are W₀ and W^s without pressure, newly made. *Caller: `adjoint/second_model_stage.py:16-17`.* The same m, β, L0, r_c: *test in `difference`, line 53 of this file.*
- *Smoothness.* d is continuously differentiable, its second derivatives are the ones computed on the cells, div d = 0, and d, ∇d, ∇²d decay at infinity like (1+R)⁻¹, (1+R)⁻², (1+R)⁻³. *Data check: `data/field_guards.py:31-41`, called for both fields at `data/format.py:113-114`, tests the smoothness of the bases, the decay and the order at the origin and on the axis; `data/format.py:64-90`, called at :123 there, tests ψ at the origin. The divergence is 0 by the formulas at `orbit/defect_program.py:134-154`. That these tests give the properties is shown on the page `orbit/defect_program.md`, section "The velocity as a field in space", conclusions 1 to 4, with κ = 0 and δ = 0. Its tests (g1) to (g5) also run in this stage itself, when `half_domain` reads the two fields (`adjoint/second_model_stage.py:16-17`). That the constants are finite is tested in the stage `format` (`data/format.py:96`).*
- All keys have k₁+k₂ ≥ 0, and no two keys are k and −k. *Caller: `_half_families`, conclusions 1 and 2, on the page `data/read.md`.* This is needed: a key with a negative sum would be left out without a report in lines 183-186 of this file.
- `sweep` calls `_plan` and `_cell` for each cell as they assume. *Caller: `orbit/box.py:874-958`. That each cell stands in the list exactly once is tested at :1154-1159, called in lines 175 and 215 of this file.*
- *Supremum.* After the second sweep the entry of each cell is not finite, or it is at least the supremum over the cell of Σ_k mult(k)·(|c₀|²+q(|c₁|²+|c₂|²))^{1/2}. *Caller: `cell_suprema`, `orbit/suprema.py:68-125`, conclusion 2 of its section with ρ = 0 and n = 0; a cell without a plan keeps 0, and there d = 0 (`plan_suprema`, :49-65). The nodes are dense enough: test :91.*
- *Sizes:* at most 2000 keys, k₁+k₂ ≤ 200, at most 2.4·10⁶ cells. *Data check: `defect/ranges.py:236-244` on the grid of the stage `norms`. That grid contains all keys and all breaks of W₀ and of W^s (`adjoint/norms_stage.py:41-42`, :54, `adjoint/norms.py:266`; the option is demanded at `final.py:187`). It has at most 10⁵ cells, at least two in t, and its breaks in x are not refined (`orbit/cell_grid.py:92`). So here there are at most 5·10⁴ cells in x and, before refining, at most 10⁵ cells. The first radial break is ≥ 10⁻³, the last inner one ≤ 1−10⁻⁵ (`defect/ranges.py:57`, for both fields :298-303). So refining with ratio 1.5 adds at most 45 radial breaks (`orbit/polynomials.py:184-197`, conclusion 3 of its section), and there are at most 10⁵ + 45·5·10⁴ cells.*
- An entry of a matrix product on the card with K terms ≥ 0 is not finite, or it is ≥ 0 and loses at most the factor 1−Ku/(1−Ku) and 2Kη absolutely. *Caller: the bound (P) on the page `arith/fma_products.md` (`product`, `matrix_vector`), switched on for this stage at `driver/stages.py:71`. The tests in line 167 of this file and at `orbit/box.py:883` are samples and supply no bound. That `@` uses only the operations that the program replaces: L15.*
- `.sum()` over n doubles is n−1 rounded additions in some order, and the maximum of an array hands on "not a number". *Specification: `Common/Assumptions.md`, section 5, for the sum; L6 for the maximum (source of PyTorch 2.9.1).*
- `on_card` brings the keys and their weights to the card without change. *Caller: `orbit/cell_grid.py:27-29`; L12.*
- Square roots and squares of arrays on the card have a relative error of at most u (10⁻⁹ would do), and a square loses at most η absolutely. *Specification: L5, a square is one product and the power 1/2 is the root. Source of PyTorch 2.9.1.*
- Arb's results contain the exact values. *Specification: Arb.*
- `w0` is the text of a positive double. *Caller: `adjoint/second_model_stage.py:18`; positive: test `adjoint/adjoint_stage.py:80-82`, in another stage.* Only `eps` and `eps_half` use it.

**Concludes.** The output is a dictionary with eight decimal texts. Changed: `second`, as described at `difference`. The precision of Arb is set back. Let w be the decimal number in the text `w0`, and L = (2π)^{−1/2}(2√w)^{−1/2}. If the eight texts are numbers, then:

| entry | is at least |
|---|---|
| d_grad | ‖∇d‖₂ at every time |
| d_laplacian | ‖Δd‖₂ at every time |
| d_0 | \|d\| at every time and every point |
| d_0_agmon | the same |
| grad_mean | (mean of ‖∇d‖₂² over all pairs of angles (a₁,a₂))^{1/2} |
| laplacian_mean | the same mean for Δd |
| eps | L·d⁺ + d°/√w, where d⁺ and d° are the first and third bound before they are written as decimals |
| eps_half | L·d⁺ + d°/(2√w) |

All norms are over the whole space. **Only d_grad and d_0 are used later** (`final.py:105`, :546-549). `defect/ranges.py:312-316` reads all eight, but tests only that each is 0 or between 10⁻¹⁰⁰ and 10¹⁰⁰.

*When there is no result.* The sums of a cell are not finite or are negative (test :195). The supremum is not finite (test :219). One of the eight numbers is not finite (`adjoint/second_model_stage.py:19` stops). d has no scalar at all on any cell: then the list of keys is missing in line 180 of this file, and the call stops with an error.

*Options.* The only caller passes no value for `nodes_per_worker`, `extra` and `cover_ratio`, so they are 8, 0 and 3. The conclusions hold for other values too, because too few nodes are stopped by the tests `orbit/cell_grid.py:284-287` and `orbit/suprema.py:91`.

*Fault word.* Lines 176 and 216 stop the run if the word is set; `sweep` reads it too, after each block of nodes (`orbit/torus.py:145`). All work of this stage runs on one stream, and line 176 comes after the first sweep, line 216 after the second. By my search no kernel used here sets it. Nothing on this page rests on these two lines, because each bound carries its own radius.

**Computes.** Exact object. For a cell C and a key k let I_C(k) be the integral of G₃. Put y_k = mult(k) if k₁+k₂ = 0, and y_k = 1 otherwise; c₀ = 1 and c_n = 2 for n ≥ 1. Then
- S = Σ_C Σ_{n≥0} c_n·(Σ_{k₁+k₂=n} y_k·I_C(k)^{1/2})², and M = Σ_C Σ_k mult(k)·I_C(k).

The same with G₁₅ for the Laplacian. The program:
- forms Ŝ and M̂ in double precision from the entries of `_cell`;
- d⁺ = (4π·RN(RN(Ŝ·RN(1+10⁻⁸)) + 10⁻²⁹⁰))^{1/2} in Arb with 300 bits, the same for M̂ and for the Laplacian;
- d_A = (d⁺·Δ⁺/(2π))^{1/2} in Arb, with Δ⁺ the bound for the Laplacian;
- ŝ = the largest entry of the second sweep, without rounding;
- d° = the smaller of the upper end of d_A and ŝ;
- writes the upper ends as decimals.

**Why.**
*From S to the norm.* Fix the time. The part of curl d with azimuthal number n ≥ 1 is 2·Re(b_n·e^{inmφ}), where b_n is the sum of the modes with k₁+k₂ = n, each times a factor of modulus 1. For n = 0 it is a real sum of modulus ≤ Σ mult(k)|·|. Different n are orthogonal in the azimuth, which gives the factors c_n. In a cell the triangle inequality of L² gives ‖b_n‖ ≤ Σ I_C(k)^{1/2}. The azimuth gives 2π, and the mirror image gives 2; it exchanges (k₁,k₂) and (k₂,k₁) and so keeps n. Hence ‖curl d‖₂² ≤ 4πS. As div d = 0 and d decays, ‖∇d‖₂ = ‖curl d‖₂ and −Δd = curl curl d (`orbit/defect_program.md`, "The velocity as a field in space", conclusion 6; nothing is added on the breaks, on the axis or at the origin, conclusion 2). The mean over both angles is Parseval's identity and gives M.
*Supremum.* |d| is at most the sum of the moduli of its modes, so ŝ is a bound. Also (sup|d|)² ≤ ‖∇d‖₂‖Δd‖₂/(2π) (conclusion 7 of the same section; d is in L⁶, because it is continuous and O(R⁻¹)). The smaller of two bounds is right only because both are.
*Rounding.* The entries lose 1.2·10⁻¹⁰. The sum over at most 2000 keys is squared, so it counts twice; then come a root (twice), a square, 201 values of n and 2.4·10⁶ cells: fewer than 2.41·10⁶ factors 1−u, that is 2.7·10⁻¹⁰. Together below 4·10⁻¹⁰, against 10⁻⁸. A wrong 10⁻⁹ in each root and square would still be paid.
*Small numbers.* Fewer than 5·10⁸ squares, each times at most 2, lose below 10⁻³¹⁴. The term 2Kη of the bound (P) costs below 10⁻³¹³ in all (K ≤ 201 for the sum over n, K ≤ 2000 for M̂). In the sum over the keys it is relative at most 2⁻⁵²⁵, because the root of a positive double is ≥ 2⁻⁵³⁷. The summand 10⁻²⁹⁰ pays all this. It also gives d⁺, Δ⁺ > 3·10⁻¹⁴⁵, so d_A > 10⁻¹⁴⁵; and ŝ ≥ 10⁻¹⁴¹, because `cell_suprema` adds 10⁻¹⁴⁰ (`orbit/suprema.py:119`). So all eight numbers are above 10⁻²⁰⁰, if w₀ ≤ 10¹⁰⁰.
*Infinity.* The tests in lines 195 and 219 of this file fail for "not a number" and for ±∞. If a later sum overflows, the bound is infinite, and the stage stops at the conversion to a fraction.
The section rests on L6 and L15, on L12 for `on_card` (`orbit/cell_grid.py:27-29`; by documents), and on the contract of `cell_suprema` (`orbit/suprema.py:107-118`).

**In Lean.** `second_model_distance.contract` (`second_model.lean`) has lines 181-207 and 222-235. The arrays of `cell_sums`, the keys with their groups k₁+k₂ ≥ 0 and the largest number ŝ of the second sweep are arguments. Let S and M be the sums under Computes, formed from any numbers I(C,k), and let S′ and M′ be the same for the Laplacian, from numbers I′(C,k). If the call returns and the eight texts are numbers:
- d_grad ≥ (4πS)^{1/2} and grad_mean ≥ (4πM)^{1/2}; d_laplacian ≥ (4πS′)^{1/2} and laplacian_mean ≥ (4πM′)^{1/2};
- take any s ≥ 0 with s² ≤ N·N′/(2π), where 0 ≤ N ≤ (4πS)^{1/2} and 0 ≤ N′ ≤ (4πS′)^{1/2}. Then d_0_agmon ≥ s. If also s ≤ ŝ, then d_0 ≥ s, eps ≥ L·N + s/√w and eps_half ≥ L·N + s/(2√w);
- eps ≥ L·d⁺ + d°/√w and eps_half ≥ L·d⁺ + d°/(2√w), with d⁺ as under Computes and d° = min(B, ŝ) for a number B ≥ (d⁺·Δ⁺/(2π))^{1/2} (in the program the upper end of the ball d_A), Δ⁺ being the number like d⁺ for the Laplacian; also (4πS)^{1/2} ≤ d⁺ ≤ d_grad and d° ≤ d_0.

A matrix product is the bound (P), and each Arb line gives any ball that contains the exact values. Assumed: at most 2000 keys, k₁+k₂ ≤ 200, at most 2.4·10⁶ cells; I(C,k) and I′(C,k) are at most (1+2·10⁻¹⁰) times the entries of `cell_sums` (`_cell`, conclusion 1: there I and I′ are the integrals of G₃ and G₁₅); ŝ ≥ 2⁻¹⁰²² if it is finite (`cell_suprema` adds 10⁻¹⁴⁰); 0 < w ≤ 2¹⁰²⁴. Not in Lean: the two sweeps and their joining; the orthogonality in the azimuth, ‖∇d‖ = ‖curl d‖, the inequality for the supremum, and that ŝ bounds |d|. The example of the file has no cells and no keys.

**Used by.** `adjoint/second_model_stage.py:18`, the only call.

**Open.** Nothing.

## Other functions

| function | lines | kind | remark |
|---|---|---|---|
| `_square_program` | 69-77 | part of `_cell` | the compiled formula ((Re a)² + (Im a)²)·w, times R⁻² if asked; kept after the first use, one for each of the two cases |
| `_ignore` | 148-149 | glue | does nothing; it stands for the function that writes the log of `sweep` (`orbit/box.py:874`, :907) |
| the four small functions at 171, 172, 211, 213 | 171-213 | parts of `second_model_distance` | hand d and the arrays to `_plan`, `_cell`, `plan_suprema` and `cell_suprema` |
