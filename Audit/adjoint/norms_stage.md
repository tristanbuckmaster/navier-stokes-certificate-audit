# adjoint/norms_stage.py

The stage "norms". It hands the stored fields to `adjoint/norms.py` in 16 parts and stores the sums and rows that come back (`run`). Then it joins the parts (`merge`).
The merge gives upper bounds for: the L² and L³ norms of the k adjoint fields ζ_j, the L² norms of the k forces b_l together, the L³ norm of the change of ∇W over the box |q_i| ≤ r_i, and the L³ norm of ∇W^s for one more field W^s, the second model.
The number `g3` for the box is formed here anew from the stored rows. It replaces the weaker one of `norm_bounds`.
All results are written upwards as decimals. They go to `final.py:106-107, 552-554, 570-572, 584-586`. `final.py` adds 10⁻²⁰ to each before use.

## Notation (used by all sections)

- u = 2⁻⁵³. RN is rounding to nearest. UP is the double next to 1+10⁻⁹ (`adjoint/adjoint_defect.py:26`). ":n" means line n of the file named last before it in the same item, or else of this file.
- k is the number of tangents W_i, adjoints ζ_j and forces b_l. r_i > 0 are the radii of the box, dβ_i = 2m·a_i with the stored numbers a_i (`d_a`), κ = Σdβ_i q_i, and kb is the held bound of |κ|.
- v_c(∇W_i) is the number of the section `l3_bound` on the page of `adjoint/norms.py`: (4π)^{1/3}·v_c is an upper bound for the L³ norm of ∇W_i over the cell c and its mirror image, at each time.
- "Finite" excludes infinity and "not a number". A failed test means that the call returns nothing. No range monitor runs in this stage, so the conclusions carry the loss λ of very small numbers (`Audit/Common/Words.md`, section 3). The page of `adjoint/norms.py` (section `norm_bounds`) estimates λ ≤ 10⁻²¹ by hand; `merge` makes this 1.1·10⁻²¹ at most, and `final.py` adds 10⁻²⁰. The numbers of this stage need no limit for the derivatives of the cut-off χ (`norm_bounds` there). One corner case is left: a bound of |κ| that is not 0 but below 2⁻¹⁰²². Then kb can be too small by up to 2⁻¹⁰⁷⁴ (`prepare` there, conclusion 1).

## `inputs` (lines 27-64)

It collects the data of the stage. It supplies properties on which `adjoint/norms.py` rests, so it has a short contract.

**Assumes.**
- The readers of `data/read.py` give the stored fields with the wanted order of decay (0 for centre, tangents and W^s, 2 for adjoints, 1 for forces). *Contract of `half_domain`, page `data/read.md`, with conclusion 8 of `_half_families` there (test `data/read.py:429-433`).*
- `without_pressure` and `common_params` as in their sections (`adjoint/adjoint_stage.py:31-34, 42-48`).

**Concludes.** Two outputs, a dictionary D and the number n₂ of second models, 0 or 1. No stored datum is changed.
1. The centre, the k tangents in order and, if n₂ = 1, W^s as the last tangent (index k) are without pressure, because it is removed (:32, 35, 41).
2. The test fields are first the k adjoints, then the k forces, each in order, and `n_adjoints` = k. They have no pressure. *Test :47-49.*
3. The cut-off χ of the centre exists (*test* :34), and the k tangents have the same one (*test* :37-38, a comparison of doubles). The cut-off of W^s is not compared. This is harmless: in `adjoint/norms.py` the results for W^s hold for every |κ| ≤ kb, and only κ = 0 is used, where χ plays no part.
4. All fields, W^s included, have the same m, β_c, L₀, r_c. *Test :62-63.*
5. `J_a` is 0, …, k−1 in this order. *Test :43-44.*
6. `radius` (all > 0 for i < k), `dbeta` and `kappa_bound` are exact fractions. For W^s the radius and dβ are 0.
7. n₂ = 1 exactly if the route is "S0". `final.py:187` demands this route, so in the certified run W^s is always there. *That its field is in the data: test :40.*

Not tested here: that m is the m of the parameters. `final.py:219` compares it for the field files. |κ| ≤ kb on the box is tested in `merge`.

**Computes.** Nothing is rounded.

**Why.** These are the tests. ∎

**Used by.** `run` (:75); `defect/ranges.py:335`, which then replaces `radius` and `dbeta` by 1 (:336) and uses only the grid.

**Open.** Nothing.

## `run` (lines 71-93)

**Assumes.**
- The unit is one of the names 0, …, 15. *Caller: `driver/worker.py:376`, with the plan made from `units`.* Each call makes a new D, and `prepare` makes the list of rows empty.
- `prepare` and `evaluate` of `adjoint/norms.py:260-324` as in their sections.

**Concludes.** Nothing is returned. The store gets, for this part: every array of S (its name with a prefix), the rows `tangent_l3`, the keys, the cells, kb, R_m, `n_adjoints`, the number of all cells, the breaks, and dβ as exact fractions. Read back they are the same numbers (*contracts of `Store.put` and `Store.get`, page `driver/store.md`*).

**Computes.** Nothing itself. The calculation runs with 300 bits for the tables, and after the test that the matrix products of the card are products of doubles, without loss of a product of size 2⁻²⁰⁰ (`orbit/box.py:34-56`).

**Why.** By reading. ∎

**Used by.** `driver/worker.py:376` (stage list `driver/stages.py:75`). The stored parts are read by `merge` (:109) and by `checks/data_conditions.py:1384-1399`.

**Open.** Nothing.

## `_decimal_up` (lines 96-99)

**Assumes.** a is finite and ≥ 0. *Test :98; "not a number" and infinity fail.*

**Concludes.** One output, a fraction D ≥ a. D > 0 also for a = 0, where D is about 10⁻³⁰⁰. If the raised number is too large for a double, the function raises an error and the merge stops.

**Computes.** D₁ = RN(RN(a·(1+10⁻¹⁴)) + 10⁻³⁰⁰); D = D₁ rounded to 18 decimal digits, as an exact fraction.

**Why.** The factor held for 1+10⁻¹⁴ is 1+90u. The product and the sum lose at most u each, and so does the decimal text, because it is the nearest one with 18 digits (*specification: `Audit/Common/Assumptions.md`, section 8, N7*). A product below 2⁻¹⁰²² loses at most 2⁻¹⁰⁷⁵, and 10⁻³⁰⁰ pays it. ∎

**In Lean.** `_decimal_up.contract` (`norms_stage.lean`; the last line is in `decimal_up.lean`): if there is a result D, then a is finite and ≥ 0, D ≥ a and D > 0. `_decimal_up.exists_result`: for a up to 2¹⁰⁰⁰ there is a result.

**Used by.** :133, :135.

**Open.** Nothing.

## `merge` (lines 102-137)

**Assumes.**
- The 16 stored parts are the results of `run` for the same data and parameters, unchanged. *Contracts of `run` and of `Store.get` (page `driver/store.md`). Same data files in all units and merges: test `final.py:283-323`. Equal dβ: test :122.*
- The parts fit together, contain each cell once, and all sums and rows are finite and ≥ 0. *Test `adjoint/norms.py:333, 337-353`, inside `norm_bounds`, called at :123 before the rows are used.*
- Each row of `tangent_l3` belongs to one busy cell c, and different rows belong to different cells. Its entry i is ≥ v_c(∇W_i) − 4.5·10⁻³⁰ for every |κ| ≤ kb. Each cell on which some ∇W_i is not 0 has a row. *Contracts of `cell_norms` (at most one new row in a call) and of `evaluate`, conclusion 2 (one row for each busy cell with planned tangents, different rows for different cells), `adjoint/norms.py:194-257, 295-324`. No cell stands in two parts: test `cover`, `adjoint/norms.py:333`.*
  - *A later test counts the rows.* `checks/data_conditions.py:1394-1396` demands as many rows as the grid has cells, and `checks/side_conditions.py:737-738` demands that this holds. The count says nothing by itself about which row belongs to which cell. But different rows belong to different cells, by the contract just named; so a pass means that every cell has its row. This counts for a run that ended with PASS; `final.py` alone does not look at it.
  - *The test `adjoint/norms.py:351` is too weak alone.* It compares only the sums of the cubes for each i, up to 10⁻⁹ relatively. Rows that it lets pass as missing could raise `g3` by a relative amount up to k²·3.4·10⁻¹⁰, and for k > 31 this is more than the reserve below.
- A row has k+n₂ entries, W^s last. *Test of the length `adjoint/norms.py:349`; order: `inputs`, conclusion 1.*
- |κ| ≤ kb for all q in the box. *Test :125-127, exact, with the bound from which kb was made; kb ≥ this bound, apart from the corner case under Notation: section `prepare` of `adjoint/norms.py`, conclusion 1.*
- At most 10⁵ cells; at most 1000 directions; 10⁻¹² ≤ r_i ≤ 1. *Data check `defect/ranges.py:238, 256, 260`. These stand in a later stage, whose result `final.py` needs (`driver/stages.py:76-77`).*
- `norm_bounds` as in its section.
- NumPy's cube of an array and its power 1/3 have a relative error of at most 10⁻⁸. *`Audit/Common/Assumptions.md`, section 8, L7 (≤ 3u); on processors with AVX512, as in the certified run, two trials (≤ 1.19u for powers), otherwise the manual of the GNU C library.* The factor 1+10⁻⁶ leaves at least 3·10⁻⁷ after the root.
- The matrix product is a sum in some order. *Specification: `Audit/Common/Assumptions.md`, section 5.*

**Concludes.** One output, a dictionary; the driver stores it as the summary of the stage. All norms are over the whole space.

| entry | the exact number, at most the entry + 10⁻²¹ (`g3`: + 1.1·10⁻²¹) | who reads it |
|---|---|---|
| `zeta_L2_sup`[j] | sup over the times of ‖ζ_j‖₂ | `final.py:570`, `checks/clauses.py:219` |
| `zeta_L3_sup`[j] | sup over the times of ‖ζ_j‖₃ | `final.py:571` |
| `beta` | (Σ_l sup over the times of ‖b_l‖₂²)^{1/2} | `final.py:572` |
| `g3` | sup over \|q_i\| ≤ r_i, \|κ\| ≤ kb and the times of ‖Σq_i∇W_i(κ) + ∇W₀(κ) − ∇W₀(0)‖₃ | `final.py:552-554` |
| `gradWs_L3` | sup over the times of ‖∇W^s‖₃ | `final.py:584-586` |
| `zeta_L2`, `b_L2`, `T3`, `far` | as in the section `norm_bounds` | only the test that they are positive, `checks/data_conditions.py:1390-1398` |
| `passed` | True, if the call ends | `final.py:158` |

- *Order.* The lists for ζ have k entries, `b_L2` has k, and `T3` has k+n₂ with W^s last.
- *Branch.* Without W^s (n₂ = 0) `gradWs_L3` is empty, and `final.py:584` then stops. The certified run has n₂ = 1 (`inputs`, conclusion 7).
- An entry that is not finite or negative stops the merge (`_decimal_up`).

**Computes.** All entries but `g3` are those of `norm_bounds`, raised by `_decimal_up`; `gradWs_L3` is the entry k of `T3`. For `g3`:
- r′_i = RN(RN(r_i)·UP) for i < k, and 0 for W^s;
- z_c = the rounded sum Σ_i row_c[i]·r′_i for each row c. NumPy forms it with `@`, which may merge a product with the following addition (a fused step, one rounding in place of two);
- g₀ = RN((4π(1+10⁻⁶)·Σ_c z_c³)^{RN(1/3)}), each step rounded;
- `g3` = RN(RN(RN(g₀·UP) + far)·UP), then `_decimal_up`.

**Why.** *Mathematics.* On a cell the triangle inequality gives ‖Σq_i∇W_i‖₃ ≤ (4π)^{1/3}Σ_i r_i v_c(∇W_i). The cubes add over the cells. The second difference is `far`. *Missing rows* (for the remark under Assumes): their part M of the sum has M^{1/3} ≤ 10⁻³Σ_i r_i V_i, with V_i³ the sum of the cubes for i, and the whole sum is ≥ Σ_i r_i³V_i³ ≥ k⁻²(Σ_i r_i V_i)³. *Rounding.* r′_i ≥ r_i. One entry of the sum over rows and cells meets at most 1.04·10⁵ roundings (the cube counts three times); they lose less than 1.2·10⁻¹¹, and the factor 1+10⁻⁶ pays them, the double for π and 10⁻⁸ for each of the two powers. The exponent RN(1/3) is wrong by less than 2⁻⁵⁴; for a base above 10⁻³⁰⁰ this costs less than 4·10⁻¹⁴, and a smaller base gives less than 10⁻⁹⁹. *Loss.* 4.5·10⁻³⁰ for an entry gives 4.5·10⁻²⁷ for z_c, and 4.9·10⁻²⁵ in `g3`. A product in z_c that is too small loses at most 2⁻¹⁰⁷⁵, fused or not; this is far less. Cubes that underflow cost less than 10⁻¹⁰⁵. The rest is the 10⁻²¹ of `far`. ∎

**In Lean.** `merge.contract` (`norms_stage.lean`) has lines 122-137 as one step: the test of κ, the rows, `g3` and the decimals. The product `@` may use fused steps, the sums are sums in some order, and a power of NumPy has a relative error of at most 10⁻⁸, or 2⁻¹⁰²¹ near 0 (L7). If it returns: the test of κ passed; for each entry other than `g3`, the number behind it is finite, ≥ 0 and not above the decimal; the rows and `far` are finite; and for all numbers v_ci from 0 to row_c[i] + 4.5·10⁻³⁰ and F ≤ `far` + 10⁻²¹,
(4π·Σ_c(Σ_i r_i v_ci)³)^{1/3} + F ≤ `g3` + 1.1·10⁻²¹.
Assumed: k+n₂ ≤ 1001, at most 10⁵ rows, 2⁻¹⁰⁰⁰ ≤ r_i ≤ 1, and rows and `far` that are ≥ 0 or +∞. Not in Lean: lines 104-121 and 123 (reading and joining the parts, `norm_bounds`); that v_c(∇W_i) is at most the row entry + 4.5·10⁻³⁰, that `far` bounds the second difference, and the triangle inequality over the cells; `passed` and the choice of `gradWs_L3`. The example of the file has no busy cell.

**Used by.** The driver, for the stage "norms" (`driver/stages.py:75`). Readers: see the table. The 10⁻²⁰ that pays the losses is added at `final.py:554, 570-572, 586`.

**Open.** Nothing.

## Other functions

| function | lines | what it is |
|---|---|---|
| `_with_second` | 22-24 | glue: true exactly if the parameter `M_route` is "S0"; used at :39, 42, 106 |
| `units` | 67-68 | glue: the names 0, …, 15 of the parts; used by the driver and at :108 |

No function of this file is a proposal, and none is never called.
