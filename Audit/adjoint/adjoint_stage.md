# adjoint/adjoint_stage.py

The stage "adjoint". It hands the stored fields to `adjoint/adjoint_defect.py` in 16 parts and stores the sums that come back (`run`). Then it joins the parts (`merge`).
The merge gives, for each of the k adjoint fields ζ_j: an upper bound for its defect, upper bounds for the couplings to the pins, and enclosures of the numbers m₀, m₁ of the final inclusion test. These come from products of the tables U, λ̄ with integrals that the stage "defect" has calculated.
All results are written upwards as decimals, or as a midpoint with an error. They go to `final.py` (lines in the table under `merge`) and to `checks/clauses.py:223-234, 365`.
Four helpers of this file (`prepare_process`, `without_pressure`, `field_names`, `common_params`) are used by `adjoint/norms_stage.py` too, and the first two by `adjoint/second_model_stage.py`.

## Notation (used by all sections)

- u = 2⁻⁵³. RN is rounding to nearest. ":n" means line n of the file named last before it in the same item, or else of this file. The field names, the slots, Δ_j and the loss λ are those of the page of `adjoint/adjoint_defect.py`.
- k is the number of tangents, forces, adjoints and pins. r_i > 0 are the radii of the box, dβ_i = 2m·a_i with the stored numbers a_i (`d_a`).
- A *ball* is an interval of the Arb library with a midpoint and a radius. *Specification used throughout: every operation of Arb encloses the exact result (`Common/Assumptions.md`, section 5), and `upper` gives a number ≥ every number of the ball (section 8 there, L3).* The stage works with 300 bits (`orbit/tables.py:39`).
- A fraction is an exact number. Reading a finite double or a finite decimal text as a fraction is exact. For infinity and "not a number" Python raises an error, and the call returns nothing.
- No range monitor runs in this stage. Lost small numbers are part of λ (`Common/Words.md`, section 3).

## `without_pressure` (lines 31-34)

**Assumes.** The field is a dictionary with a list of families, and each family names its scalar. *Caller: `half_domain` of `data/read.py`, at :56, :58; `adjoint/norms_stage.py:32, 35, 41`; `adjoint/second_model_stage.py:16, 17`.*

**Concludes.** One output, a new dictionary: the same field without the families of the pressure. All other entries are the same objects; the argument is not changed. The stored count of families is not corrected. This is harmless: `field_on_card` counts again (`orbit/families.py:128`).

**Computes.** Nothing is rounded.

**Why.** It keeps a family exactly if its name is not that of the pressure. ∎

**Used by.** As under "Assumes".

**Open.** Nothing.

## `common_params` (lines 42-48)

**Assumes.** The parameters hold k and a list of radii as exact numbers. *Caller: `data/read.py:1128-1161`.*

**Concludes.** Three outputs: the parameters unchanged, k, and the k radii as exact fractions, all > 0. *Test :47; for k ≥ 1 (`data/read.py:769`) the list is not empty.*

**Computes.** Nothing is rounded.

**Why.** It is the test. ∎

**Used by.** :54, :160; `adjoint/norms_stage.py:30, 105`.

**Open.** Nothing.

## `inputs` (lines 51-99)

It collects the data of the stage. It supplies the properties on which `adjoint/adjoint_defect.py` rests, so it has a short contract.

**Assumes.** The readers of `data/read.py` give the stored fields, each with its half of the domain and with the wanted order of decay (0 for base state and tangents, 2 for adjoints and pins). *Caller: `half_domain` and `potentials`. The page `data/read.md` concludes it: `_half_families`, conclusions 5 and 8, for the fields, `potentials`, conclusions 1 to 7, for the potentials.*

**Concludes.** One output, a dictionary D. No stored datum is changed.
1. D holds the base state, k tangents, k adjoints, k pins, k potentials and k potential pressures, each list in the order 1, …, k. Base state and tangents are without pressure. The pins enter as they are stored, without any factor. The pressures π of the potentials stay in D, and ∇π is a part of the remainder. This is allowed: ∫∇π·v = 0 for every test field v with div v = 0, so ∇π does not change what the defect does to v. *Argument by hand in `Audit/data/read.md`, section `potentials`; it does not need that π is continuous.* For n = 0 the pressure can be discontinuous at the origin; no line tests it.
2. Base state, tangents, adjoints and pins have no pressure. *Test :74-77.*
3. The cut-off χ exists, and the tangents have the same one. *Test :66-67; it compares lists of doubles, so it is exact.*
4. All fields and potential pressures have the same m, β_c, L₀, r_c. *Test :68-71.* This m is the m of the parameters. *Test :72-73.*
5. `J_a` is 0, …, k−1 in this order. *Test :78-79.* So row n of every later list belongs to the adjoint n.
6. ρ_i > 0 for k weights, and w₀ > 0. *Test :80-82.* r_i > 0: `common_params`.
7. `radius`, `rho`, `w0`, `dbeta` = 2m·a_i and `kappa_bound` are exact fractions. `n_sharp` is a whole number; its size is tested at `adjoint/adjoint_defect.py:625`.
8. `couplings` are the doubles RN(c_jl), row j for the adjoint j, column l for the pin l; each exact c_jl is 0 or at least 2⁻¹⁰²² in size. *Data check `data/read.py:772-780`.*

Not tested here: the cut-off of adjoints, pins and potentials (it plays no part for them: beyond R_m they have only keys with w = 0, by the test `adjoint/adjoint_defect.py:271-274`; for adjoints and pins `data/format.py:156-159` compares it, the potentials are not in its list of files, :34-41 there), and Σ|dβ_i|r_i ≤ `kappa_bound`, which `merge` tests.

**Computes.** Nothing is rounded here.

**Why.** These are the tests. ∎

**Used by.** `run` (:110); `defect/ranges.py:333`, which then replaces `radius` and `dbeta` by 1 (:336) and uses only the grid.

**Open.** Nothing.

## `run` (lines 106-121)

**Assumes.**
- The unit is one of the names 0, …, 15. *Caller: `driver/worker.py:376`, with the plan made from `units`.*
- `evaluate`, through `run` of `adjoint/adjoint_defect.py:657-659`, as in its section.

**Concludes.** Nothing is returned. The store gets, for this part: the array S (k rows, 10 columns), the list of cells, the breaks in t and x, the number of rechecked cells, the number of all cells, and m. Read back they are the same numbers: arrays are stored bit by bit, doubles as hexadecimal text, and a checksum is compared when they are read (`driver/store.py:38-39, 144-153, 178-206`). Every 97th busy cell of the part and its busy cells in the corners of the grid are calculated twice (see `prepare` on the page of `adjoint/adjoint_defect.py`).

**Computes.** Nothing itself. The calculation runs with 300 bits for the tables, and after the test that the matrix products of the card are products of doubles (`orbit/box.py:34-56`).

**Why.** By reading. ∎

**Used by.** `driver/worker.py:376` (stage list `driver/stages.py:74`). The stored parts are read by `merge` (:163), and S once more by `checks/data_conditions.py:1380-1386`.

**Open.** Nothing.

## `_decimal_up` (lines 124-129)

**Assumes.** The input a is a ball of numbers of which some are ≥ 0, or a double a ≥ 0. *Caller: :153 and :229 (moduli), :224 (`delta`, a sum of roots; section `dual_norm_bounds`), :227, :230 (roots), :240 (the constant 0 or a sum of roots).* There is no test of the sign here, unlike in `adjoint/norms_stage.py:98`.
- For a ball: `float` of the upper end has a relative error of at most 80u, and an absolute one of at most 2⁻¹⁰⁷⁴ below 2⁻¹⁰²². *Specification: `Common/Assumptions.md`, section 8, L3; source of python-flint 0.9.0.* (A double is taken as it is.)

**Concludes.** One output, a fraction D ≥ 0 with D ≥ every number of a, or D ≥ a. If a is infinite or not a number, or if the raised number is too large for a double, the function raises an error and the merge stops. D = 0 only if a is exactly 0.

**Computes.** If a is exactly 0 (for a ball: midpoint and radius 0): D = 0. Otherwise v = the upper end of a as a double, D₁ = RN(RN(v·(1+10⁻¹⁴)) + 10⁻³⁰⁰), and D = D₁ rounded to 18 decimal digits, as an exact fraction.

**Why.** The factor held for 1+10⁻¹⁴ is 1+90u. The losses are 80u for v, u for the product, u for the sum, and 5·10⁻¹⁸ < u for the decimal text: together less than 84u. For an upper end below 2⁻¹⁰²² the conversion and the product lose at most 2⁻¹⁰⁷³, and the summand 10⁻³⁰⁰ pays it. The text of infinity or of "not a number" is not a fraction. ∎

**In Lean.** `_decimal_up.contract` (`adjoint_stage.lean`; the last line is in `decimal_up.lean`). If there is a result D: D ≥ 0, D is not below any number of a, a double a is finite, and D = 0 only if a is exactly 0. Assumed: a ball has a number ≥ 0, a finite double is ≥ 0. For a ball, Lean takes the upper end at 300 bits (not below the exact one, above it by at most 2⁻²⁹⁹ relatively) and `float` of it with a relative error of at most 2u, or η near 0. This asks more than the 80u above; L3 gives it (the nearest double). The decimal text has a relative error of at most 5·10⁻¹⁸ (N7). Balls that are not finite are not modelled. `_decimal_up.exists_result`: there is a result for a double up to 2¹⁰⁰⁰ in size and a ball with upper end up to 2⁹⁹⁸.

**Used by.** :153, 224, 227, 229, 230, 240.

**Open.** Nothing.

## `_ball` (lines 132-137)

It turns a stored number into a ball. A pair (mid, rad) gives a ball that contains the interval [mid−|rad|, mid+|rad|]; any other number gives a ball that contains the exact fraction. Assumed: each part is a fraction, or a decimal text, which is read as an exact fraction. *Caller:* `data/read.py:770-775, 1128-1156` gives fractions for U, s, λ̄, c, ε_s, and `common_params` for the radii. `defect/defect.py:65-68, 268-273` gives pairs of decimal texts for the pairings. Infinity, "not a number" and any other text raise an error. Its helper `exact_arb` (`orbit/tables.py:59-63`) encloses the fraction with 300 bits. The callers use only that the ball contains every number of the interval. Used at :193, 194, 195, 197, 207, 214, 227, 229, 230, 233, 235.

## `_upper_sqrt` (lines 140-142)

It returns a ball that contains √(o), with o the upper end of the ball v; so its upper end is ≥ √x for each x ≥ 0 in v. If o < 0 the result is "not a number", and `_decimal_up` then stops. This cannot occur, because every caller gives a sum of squares (:213, 215, 217, 227, 230). For the empty sum v = 0 it returns 0.

## `_upper_square` (lines 145-147)

It returns a ball that contains M², with M the upper bound of |x| over the ball v; so its upper end is ≥ x² for each x in v. The callers use only this (:213, 215, 217, 227, 230).

## `_midpoint_and_error` (lines 150-153)

**Assumes.** v is a ball that contains the exact number. *Caller: :233, :235.* Subtraction and modulus of balls enclose. *Specification: Arb.*

**Concludes.** One output, a pair of fractions (t, D) with |x − t| ≤ D for each x in v. If v is not finite, the merge stops.

**Computes.** t = the midpoint of v, written with 30 decimal digits and read as an exact fraction. D = `_decimal_up` of the modulus of v − t.

**Why.** The bound D is formed with the t that is returned, so it does not matter how t was rounded. ∎

**In Lean.** `_midpoint_and_error.contract` (`adjoint_stage.lean`): D ≥ 0 and |x−t| ≤ D for each x in v, whatever fraction t is. It assumes what `_decimal_up` concludes; `_decimal_up.decimalUpContract` proves this for the Lean `_decimal_up`. The difference and the modulus are any balls that contain the values. Balls are finite in Lean, so the stop for a v that is not finite is not stated.

**Used by.** :233, :235.

**Open.** Nothing.

## `merge` (lines 156-244)

**Assumes.**
- The 16 stored parts are the results of `run` for the same data and parameters, unchanged. *Caller: `run`; the checksum `driver/store.py:178-192`. Same data files in all units and merges: test `final.py:283-323`.*
- Each part rechecked at least one cell, and all have the same m ≥ 3, equal to the m of the parameters. *Test :173-176.*
- Σ|dβ_i|r_i ≤ the bound of κ used in `run`. *Test :186-188, in exact fractions.*
- The parts together contain each cell of one grid once, and the sums are finite and ≥ 0. *Test `adjoint/adjoint_defect.py:664-668`, inside `dual_norm_bounds`.*
- The pairings of the stage "defect" enclose the integrals: `pair_b`[j][l] ∋ ⟨b_l, ζ_j⟩, `pair_F0`[j] ∋ ⟨F₀, ζ_j⟩_inner, `pair_Fe`[j][i] ∋ ⟨F_i, ζ_j⟩_inner, with the index of the adjoint first. F₀ is the defect of the centre and F_i its derivative in the direction q_i, as on the page of `defect/defect.py`. "Inner" means: only over the radial cells on which χ is 0, that is R ≤ R_m. What the far cells add, for all of the defect D^q together, is bounded by `res`. *Caller: `norms_bounds` (`defect/defect.py:262-276`), whose page concludes this up to a loss of very small numbers; `pair_b` is there the pairing over all rings.* The radii pay the loss (Why, *Loss in the pairings*). This uses L4, in a weak form, and L5: *specification*, `Audit/Common/Assumptions.md`, section 8 (source of FLINT 3.6.0 and of PyTorch 2.9.1). *The stage runs before this one: `driver/stages.py:74`.*
- Sizes: λ̄ has k rows of k entries and λ̄⁰ has k entries. *Data check `data/read.py:774-776`.* U has k rows of k entries. *Test `final.py:612`; a missing entry raises an error here.* The couplings have k rows of k entries. *Data check `data/read.py:777-780`.*
- `J_a` is 0, …, k−1. *Test :78-79 in `run`, and again `final.py:631`.* This function itself does not test it.
- ρ_i > 0 and w₀ > 0, which `dual_norm_bounds` needs. *Test :82, in every `run`, with the same parameters; `merge` does not repeat it.*
- `dual_norm_bounds` as in its section. Its loss λ is at most 2·10⁻³⁵ in `norms` and 10⁻³¹ in `delta`, in a run in which the stage `ranges` passed. *Later test: `final.py:117, 155-162, 267` needs that stage. It also uses w₀ = 39/50 (clause `checks/clauses.py:334-335`).*

**Concludes.** One output, a dictionary; the driver stores it as the summary of the stage. No stored field is changed. In the table n = j is the number of the adjoint, i that of a tangent, l that of a force or pin.

| entry | what is true | who reads it |
|---|---|---|
| `delta_adj`[j] | ≥ Δ_j − 10⁻³¹, with Δ_j of the section `dual_norm_bounds`; so with the 10⁻²⁰ that both readers add it is ≥ Δ_j | `final.py:569, 636`; `checks/clauses.py:224, 229` |
| `norms`[j] | the ten doubles N of `dual_norm_bounds`, unchanged; each is too small by at most 2·10⁻³⁵ | `checks/clauses.py:224-231` |
| `c_norm`[j] | ≥ (Σ_l c_jl²)^{1/2}, with the exact couplings | `final.py:475` |
| `c_sup`[j][l] | ≥ \|c_jl\| | only its length, `final.py:626` |
| `e_row`[j] | ≥ (Σ_l(⟨b_l, ζ_j⟩ − U_lj)²)^{1/2}, up to the loss of `pair_b` | `final.py:638` |
| `m0`[j] | (t, D) with \|x − t\| ≤ D for x = Σ_l U_lj·λ̄⁰_l − ⟨F₀, ζ_j⟩_inner, up to the loss of `pair_F0` | `final.py:645` |
| `m1`[j][i] | the same for x = Σ_l U_lj·λ̄_{i,l} − ⟨F_i, ζ_j⟩_inner, up to the loss of `pair_Fe` | `final.py:639` |
| `m2`, `res` | the entries of the stage "defect", unchanged | `final.py:641-645` |
| `d_sup` | the constant 0 | `final.py:268, 590`; `checks/clauses.py:365` |
| `pin_norms` | the constant 1, k times | `final.py:254` |
| `n_rechecked` | the number of cells calculated twice, > 0 | `final.py:270` |
| `delta_Ms`, `parts` | 0 for `J_s` empty; the terms of `delta` | nobody |
| `passed` | True, if the call ends | `final.py:158` |

- *The two constants.* They are not calculated, and `final.py:254` and `:268` compare constants only, so these tests show no more than the number k. The reasons lie elsewhere. The pins enter this stage without a factor (`inputs`, conclusion 1; slots 12-14 of kind "X" in `adjoint/adjoint_defect.py:45-125`): this is what 1 means. The target value of a pin is by definition its value at the centre field, so the pins have no defect: this is what 0 means. The second reason is a definition of the mathematics; no line of the program shows it.
- *Branches.* `J_s` not empty (:209-218): not covered here. No certified call takes it, since `final.py:190` and `:631` demand that `J_s` is empty and that `J_a` is complete. With another `J_a` the rows of the pairings would also not fit to n. The case that λ̄ has no entry for an index (:202-203) does not occur, since all k are read.

**Computes.** `delta` by `dual_norm_bounds` in doubles, raised by `_decimal_up`. All else in balls of 300 bits: sums of products U_lj·λ̄_l minus a pairing, sums of `_upper_square` and then `_upper_sqrt`. dβ_i = 2m·a_i is exact.

**Why.** All ball operations enclose. `_upper_square`, sums and `_upper_sqrt` keep upper ends. The last step is `_decimal_up` or `_midpoint_and_error`. For `delta_adj` the claim is that of `dual_norm_bounds`, raised once more. ∎

*Loss in the pairings* `pair_b`, `pair_F0`, `pair_Fe`, `m2` (estimate by hand: `Audit/orbit/box.md`, `add_pairing`, Why, 3 to 5). A limit is needed only in a call in which one of the two rows is *tiny* and not exactly 0: its error length plus 1.01·n·u times its length is below 2·10⁻¹⁴⁹. Then 10⁹⁸ for the length and the error length of the *other* row is enough. No line excludes tiny rows or tests the lengths, but by `Common/Lengths.md` they are at most 6·10⁹² in a run that ended with PASS. So the radii pay the loss, and `merge` hands on nothing in `e_row`, `m0`, `m1`, `m2`. The one 10⁻²⁰ at `final.py:645` would also pay for all four together, for lengths up to 10¹²⁰ (`Audit/final.md`, `last_inequalities`, conclusion (f); it uses μ = 1, a later clause).

**In Lean.** `merge.contract` (`adjoint_stage.lean`) has lines 184-188 and 200-236 with `J_s` empty, as one step. If it returns: the test of κ passed; each `delta_j` is finite and `delta_adj`[j] ≥ `delta_j`; `c_norm`, `c_sup`, `e_row`, `m0`, `m1` are as in the table, for all numbers of the balls; `d_sup` = 0, `delta_Ms` = 0 and `pin_norms` = 1. Assumed: `delta_j` ≥ 0 where it is finite (a sum of roots, `dual_norm_bounds`); each operation on balls gives a ball that contains the exact values. Not in Lean: reading and comparing the parts; `dual_norm_bounds`, so also not that `delta_adj`[j] ≥ Δ_j − 10⁻³¹ and nothing about `norms` and `parts`; that the balls of the pairings enclose the integrals, and the loss in them; the entries `m2`, `res`, `n_rechecked`, `passed`.

**Used by.** The driver, for the stage "adjoint" (`driver/stages.py:74`). Readers: see the table.

**Open.** Nothing.

## Other functions

| function | lines | what it is |
|---|---|---|
| `prepare_process` | 25-28 | glue: switches on the kernels that keep the low parts of balls (`arith/balls.py:45-48`) and starts the 8 processes for the tables (`orbit/tables.py:51-56`); both kinds of kernels enclose, so no contract rests on it; used at :108, `adjoint/norms_stage.py:73`, `adjoint/second_model_stage.py:14` |
| `field_names` | 37-39 | glue: the names prefix_01, …, prefix_k; used at :59, 61, 63, 64, `adjoint/norms_stage.py:36, 45, 46` |
| `units` | 102-103 | glue: the names 0, …, 15 of the parts; used by the driver and at :162 |
| `merge.combination` | 200-204 | part of `merge`: the ball of Σ_l U_lj·λ̄_l |
| `merge.column` | 209-210 | part of `merge`, only for `J_s` not empty: never called in the certified run |

No function of this file is a proposal.
