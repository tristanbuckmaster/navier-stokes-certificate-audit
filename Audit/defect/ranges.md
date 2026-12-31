# defect/ranges.py

A double cannot hold a nonzero number below 2⁻¹⁰⁷⁴, and a sum or product of many large numbers can leave the range of the doubles. Several stages estimate by hand how much such losses can cost. These estimates start from limits for the data and for the factors in the sums. This file tests these limits.
It bounds no norm itself. A test that fails stops the stage. The file has two units: `round_off` looks at the field files, the radii and the summaries of the stages defect and second model; `adjoint_sizes` builds the grids of the stages adjoint and norms again and measures weights, tables and nodes.
The stage runs after the four stages it reads (`driver/stages.py:76`). `final.py` needs its result: every stage must say that it passed (`final.py:155-162`, called at `final.py:807`), and it reads the number `floor` (`final.py:117, 267`). `checks/side_conditions.py:584` compares the stored sizes a second time.
So most of these tests have no caller that uses a value. Their users are the hand estimates on other pages.

**Notation.** u = 2⁻⁵³. RN is rounding to nearest. ":n" means line n of this file. G is the double nearest to 1+10⁻⁹ (:179); G = 1 + 9.007·10⁶u. A *ball* is a triple (h, l, r) of doubles; it stands for all z with |z−h−l| ≤ r. ("Encloses" in `Audit/Common/Words.md`, section 2, asks in addition that l is small; where this page needs that, it says so.) t = R/(R+L₀) is the radial variable, x = cos θ, q = 1−x². A *key* is a pair (j₁, j₂) of integers, the index of a mode. A *pass* is a letter that names one of the integrals of the stage defect; each pass is shared by 8 parts.

A failed test raises an error (`arith/checks.py:8-11`). Nothing in this file catches it: the unit ends without a result. "Not a number" makes every comparison false, so it fails a test of the form a ≤ b.

## `require_finite` (lines 29-31)

**Assumes.** The arguments are lists of real or complex arrays of doubles, or single doubles. *Caller: :83, :103, :209, :350.* An array of another type stops with an error.

**Concludes.** No returned value. If the call ends, no entry is infinite or "not a number". A complex entry passes only if both parts are finite. An empty list or an empty array passes and says nothing.

**Computes.** Exact tests, no rounding.

**Why.** NumPy's test looks at each entry. *Specification.* ∎

**Used by.** `field_data_size` (:83), `smallest_accumulated_radius` (:103), `factor_sizes` (:209), `_adjoint_sizes` (:350). They use: maxima and minima taken afterwards are true maxima and minima.

**Open.** Nothing.

## `exact` (lines 34-38)

It returns the exact rational value of a number. A fraction comes back unchanged. An integer or a double gives its exact value; a text with "0x" gives the exact value of that double; a decimal text or a text "a/b" gives exactly the number written there (`data/exact.py:29-42`). A truth value, a number that is not finite and a text that is no number stop with an error. So there is no rounding and no silent default. The callers (:110, :147, :162-164, :253-254) use only this. Where the text is a rounded decimal, the value is that of the text. The stages after this one read the same text.

## `field_data_size` (lines 68-93)

**Assumes.**
- `index` is the header of a field file and `values` its array of complex doubles. *Caller: `_round_off` (:302), with `data/read.py:179-205` and `data/read.py:213-224`; the type is tested at `data/read.py:219-222`.*
- `start` ≥ 0 and `count` ≥ 0. *Test `data/read.py:197-199`.*
- The entries `start` to `start`+`count` lie in the array. This function does not test it; a slice that is too long is cut without a message. *Test `data/read.py:231`, in each stage that reads the field.*
- A mesh has increasing breaks and positive scales. It is not tested here; a negative width would pass the first test at :52. *Test `data/read.py:143-149`, called at `data/read.py:156` and `data/read.py:165` whenever a stage reads the field: increasing, positive scales, last break 1; in t the first break is 0; in x the mesh is symmetric about 0 (:169-172 there).*

**Concludes.** One output: the largest modulus of a real or imaginary part of a coefficient, an exact double; 0 if there is none. The caller only records it. If the call ends, then for this file:
1. *Keys.* At most 2000 different keys **are stored**, and |j₁|, |j₂| ≤ 100. For a stored key with j₁ ≠ j₂ and j₁+j₂ ≠ 0 the reader adds the partner (j₂, j₁) (`data/read.py:416-423`). So the field that is used has at most 4000 keys, not 2000.
2. *Constants.* 3 ≤ m ≤ 20, 0 < β_c ≤ 40, 10 ≤ L₀ ≤ 100, 10 ≤ r_c ≤ 200.
3. *Coefficients.* All are finite; real and imaginary parts are ≤ 5·10⁵ in size.
4. *Powers in front of a scalar.* e₀, e₁ ≤ 4 and k_x, k_q ≤ 2. Only upper limits; that they are ≥ 0 is tested at `data/field_guards.py:29`.
5. *Each mesh of piecewise polynomials that a scalar uses.* Its parameters have p+nl ≤ 50, so the degree is ≤ 48. Let H be the exact half width of a cell and s the smaller scale of its two ends. Then H ≤ 10s(1+4u).
6. *Radial meshes.* For each cell [a, b]: min(b(1−a), 1/4) ≤ 200H(1+5u). The second break is ≥ 10⁻³, the last but one is ≤ 1−10⁻⁵.
7. *Angular meshes* (the whole mesh on [−1, 1]): H ≥ 2·10⁻⁴(1−2u).

A scalar whose space is the constant function has no mesh and needs no limit. A header without scalars passes with result 0.

**Computes.** The numbers above with the half width RN(b−a)/2, RN(10s), RN(b·RN(1−a)). All other comparisons are exact. The rounded limits 10⁻³, 10⁻⁵ and 2·10⁻⁴ are slightly above the decimal numbers, so they are on the safe side.

**Why.** Each difference and each product has a relative error ≤ u; differences do not underflow. For the last but one break c the difference 1−c is exact if c ≥ 1/2; if c < 1/2 the limit holds anyway. The maximum of the moduli is exact, because the entries were tested first (:83). ∎

**Used by.** `_round_off` (:302), for the state, the second model, all tangents, forces and adjoints. **Not for the generators and the potentials,** although the stage adjoint uses them too (`adjoint/adjoint_stage.py:62-64`): for them the limit 48 of the degree is not tested; see `_round_off`, conclusion 1. Pages that rest on it: `Audit/bounds/second_model_suprema.md`, `Audit/bounds/traced_modes.md`, `Audit/bounds/cell_polynomials.md`, `Audit/cells/suprema.md`, and the hand estimate for `defect/defect.py`. Two more:
- `Audit/holds/enclosures.md`, (D6) and (D7), for the forces: conclusions 1, 2, 5 and 6, and the limit 4 of conclusion 4. They limit the number of rings that a cell can reach (`holds/enclosures.py:597`) and the lost small numbers there.
- `Audit/defect/projected.md`, for the state: conclusions 1 to 3 (`projected_defect`), 6 (`log_majorant`, `piece_moments`, `fit_residual`). In `log_majorant` the first break ≥ 10⁻³ gives the lower limit for the upper side of a piece.

*What the limit 2000 supplies.* It is for stored keys, not for keys in use. Nobody needs more than the following.
- *Keys that carry velocity:* at most 2000, partners included. The test at :244 gives this. Its two grids contain all velocity keys of the centre, tangents, forces, adjoints, generators and potentials, and those of the second model, because `final.py:183-187` demands `M_route` = S0.
- *Keys of the centre or of a tangent that carry only pressure* are not counted there: the stages adjoint and norms drop the pressure (`adjoint/adjoint_stage.py:56-59`, `adjoint/norms_stage.py:32-36`), the stage defect reads it (`defect/defect.py:345`), and so does the stage of the projected defect (`defect/projected_stage.py:50`), whose page asks for no limit of the number of keys. For them conclusion 1 gives 4000. This is enough for the estimate of the lengths in the stage defect (page `Common/Lengths.md`), which uses only |j₁|, |j₂| ≤ 100, that is at most 40401 keys. Besides, the pressure enters the defect only linearly, as one added term in three components (`orbit/defect_program.py:209-212`), and forces and adjoints have none (test `defect/defect.py:346-347`). So twice as many keys at most double this part. The pairings with the largest estimate, those of second order, contain no pressure at all.
- *Labels of the second model:* `bounds/second_model_suprema.py` does not use :72. Its limit is 1200, tested on the stored list at `checks/clauses.py:862`.

**Open.** Nothing.

## `smallest_accumulated_radius` (lines 96-106)

**Assumes.**
- `parts` are the 8 parts of one pass. Each is a list of matrices of radii, one for each kind of pairing. *Caller: `_round_off` (:304-310) with 8 = `PARTS` (`defect/defect.py:32`).*
- The radii are finite and ≥ 0, and they are the doubles that the card had. *Caller: `orbit/box.py:1186-1191` tests that they are finite; `orbit/box.py:540-557` starts from 0 and only adds numbers ≥ 0. The stage defect writes each double as hexadecimal text and reads it back without error (`defect/defect.py:291-292, 311-312`).*
- Matrices of the same kind have the same shape in all parts. *Caller: the shape is the number of fields times the number of test fields, `orbit/box.py:552-553`.* Shapes that do not fit stop with an error, except that a matrix with one row or column would be repeated. This cannot happen here, because all parts work with the same fields.

**Concludes.** One output, a double ≥ RN(10⁻³⁰), the smallest rounded sum. If the call ends: for each kind of pairing and each entry, the exact sum of the radii over the 8 parts is ≥ 10⁻³⁰(1−9u). This is the sum that the stage defect forms with exact fractions (`orbit/box.py:1172-1177`) and uses as radius. A part that lacks a kind counts as 0. No kind at all is refused (:102).

**Computes.** The sum over at most 8 parts, in order, each addition rounded. Then the minimum.

**Why.** At most 8 additions of numbers ≥ 0, each with relative error ≤ u, also for tiny numbers. The sums are finite (:103), so the minima are true minima. ∎

**Used by.** `_round_off` (:310). The estimate behind it: each radius contains a factor 1+10⁻⁶ that is not needed in full. A loss of small numbers far below 10⁻³⁰ is therefore paid by a radius ≥ 10⁻³⁰. The sizes of these losses belong to the pages of `orbit/box.py` and `defect/defect.py`; the estimate for the stage defect stands on the page `Common/Lengths.md`.

**Open.** Nothing.

## `check_tangent_suprema` (lines 109-111)

It returns nothing. If the call ends, each number in `U_sup` is ≤ 10¹⁰, compared exactly. `U_sup` has one upper bound for sup|U_i| for each tangent, as decimal text (`defect/defect.py:219`; the text is rounded up by `defect/defect.py:57-62`). So the suprema themselves are ≤ 10¹⁰. An empty list stops with an error. A text that is not a finite number stops with an error. *Caller: :313, with the summary of the stage defect.* What is used: factors sup|U_i| in the hand estimates are at most 10¹⁰.

## `recorded_numbers` (lines 133-148)

It goes through a summary (dictionaries and lists inside each other) and returns the list of all its numbers, each with its place and its exact value. Truth values and empty entries (`None`) are left out. A double that is not finite, or a text such as "nan" or "inf", stops the call. A text that is not a number is **left out without a message** (:126-128). So a bound written in an unknown form would escape the test. That does not happen here: *callers* (:284, :286, :316) give the summary of the stage defect, whose bounds are decimal texts from `defect/defect.py:57-62` and `defect/defect.py:199`, and that of the second model, whose numbers are exact fractions (`adjoint/second_model_stage.py:19`), stored as texts "a/b" (`driver/store.py:40-41`). Both forms are read. (A fraction that is not yet text would be left out too. There is none: a summary is read back from its file, `driver/store.py:239-241`.) The option `skip` is always empty. The callers use: every bound and every radius is in the list, with its exact value.

## `check_magnitudes` (lines 151-158)

If the call ends, each number of the list is 0 or has a modulus between 10⁻¹⁰⁰ and 10¹⁰⁰. The comparison is exact. *Callers: :315 with `defect_bounds`, :316 with `recorded_numbers`; the entries are exact fractions.* It returns the count of the nonzero numbers and the smallest modulus as a rounded double; both are only recorded. A list with only zeros, or an empty list, stops with an error.
A zero passes. The test does not show that the true value is 0. That must come from the place that writes the bound: the stage defect writes "0" for a bound only if the Arb number is exactly 0, and otherwise adds 10⁻³⁰⁰ (`defect/defect.py:57-62`; the lower bound `gradW_lower` is written without this, :199 there). A later stage demands that the bounds of the stage defect are > 0 (`checks/data_conditions.py:1213-1252`; not `x_star_pi`, `x_star_box_pi`, the two lists `terms` and `kappa_bound`). What is used: a bound that is not 0 is so large that its spare factor pays for lost numbers far below 10⁻¹⁰⁰.

## `check_rule_parameters` (lines 161-172)

It returns nothing. If the call ends, then, all compared exactly:
- the bound of |κ| for the stage defect is ≤ 1 (no lower limit; κ is the change of the growth exponent);
- |da/dq_i| ≤ 1 for each direction, all entries of λ̄ and λ̄⁰ are ≤ 10 in size, and there are at most 100 directions;
- the breaks of the common grid in t and in x are finite and increase strictly from 0 to 1;
- the second break in t is ≥ 10⁻³, the last but one is ≤ 1−10⁻⁵, the last but one in x is ≤ 1−4·10⁻⁴;
- at most 300 breaks in t and 100 in x.

*Caller: :318-319, with the parameters of the run.* They are exact fractions, and doubles for the breaks (`data/read.py:766-776`, `data/read.py:1166-1170`, where the order of the breaks is tested too). The differences 1−t are exact for t ≥ 1/2; for t < 1/2 the test holds anyway. The rounded limits lie above the decimal ones. `checks/data_conditions.py:548-555` repeats the test of the breaks with fractions.
What is used: the grid of all passes of the stage defect contains these breaks, and every break of a field is among them (`defect/defect.py:412-414`). The program refines the grid afterwards and adds the knots of the cut-off χ. The limits here are for the breaks before that.

## `factor_sizes` (lines 202-230)

**Assumes.** (All from the only caller, `_adjoint_sizes`, :352-365.)
- `radial_weights`, `angular_weights`: the ball arrays of all weight rules of the grid, in the mode in which the error of the rule is added to the weight (`signed` = 0). Each has r ≥ 0. *Caller: `orbit/tables.py:213-318` with `arb_to_ball` (`orbit/tables.py:66-72`), conclusion 1.* Only item 5 uses |l| ≤ RN(u|h|) as well. *Test `orbit/cell_grid.py:38`, made by the stage when it takes the weights (`orbit/cell_grid.py:297`).*
- `tables`: the ball arrays of all tables of basis functions. *Caller: `orbit/tables.py:163-175`.*
- `radial_nodes`: the first numbers of the balls of R = L₀t/(1−t) at the nodes, all R > 0, each with relative error ≤ 2u. *Caller: `orbit/cell_grid.py:45-69`. That the Arb intervals of the Gauss nodes are narrow: `Audit/Common/Assumptions.md`, section 8, L4; a count in the source of FLINT 3.6.0 gives less than 2⁻²⁶² of the number. Here a relative error of 10⁻¹⁰ would do. R > 0 because L₀ > 0 (test `data/read.py:239`) and Gauss nodes lie inside the cells.*
- `nodes_per_side` = N ≥ 1, the largest number of nodes of any rule in one direction. *Caller: :342-343.*
- `last_x_cell` = (a, b) is the last cell in x. Here b = 1. *Test `orbit/cell_grid.py:95-100`.* So the other branch at :208 (b < 1) is not taken by any call.
- `last_rule_node` = ξ is the last node of the rule with N nodes on [0, 1], correct to 10⁻¹⁵. *Caller: :361, `orbit/tables.py:85-91`.* The same entry L4; here 10⁻⁶ would do.
- `coefficient_max` ≥ (1−9·10⁻¹⁰)|c| for each coefficient c. *Caller: :349-351; the modulus is PyTorch's.* See `_adjoint_sizes`, Assumes.

**Concludes.** One output, a dictionary x. If the call ends, all weights, tables, nodes and ξ are finite (:209-210). The numbers formed from them can still overflow to infinity; then `check_factor_sizes` refuses them.
1. `cell_nodes` = N², `cells`, `nodes` = `cells`·N², `keys`, `key_max` = max(|j₁|, |j₂|) over all keys of the grid, `fields`: exact whole numbers.
2. `table` ≥ |h|+|l|+r for each table entry, so ≥ the modulus of the exact entry. `coefficient` ≥ |c| if `coefficient_max` ≥ 2⁻¹⁰²² (below that number rounding to nearest can leave the factor G without effect; then only |c| ≤ 2⁻¹⁰²¹ holds). `r_max` ≥ R and `r_inv` ≥ 1/R at each radial node of the grid with 2⁻¹⁰⁰⁰ ≤ R ≤ 2¹⁰⁰⁰ (outside this range rounding can lose more than G pays).
3. `inverse_q` ≥ 1/q at each node of each cell, if N ≤ 100.
4. `weight_min_radial` and `weight_min_angular`: if such a number is > 0, then it is ≤ h for the first number h of each single weight of its kind, so all these h are > 0. (If it is negative it can lie above h: the division by G makes a negative number larger. Example h = −1, l = r = 0: −1/G > −1. `check_factor_sizes` refuses this case.)
5. *The weight that the stages use.* The product of a radial ball and an angular ball is a ball (a₀, a₁, a₂), and the stages take W′ = the rounded number UP·(a₀+|a₁|+a₂) (`adjoint/adjoint_defect.py:353-355`, `adjoint/norms.py:203-205`; UP = G). Suppose `weight_min` ≥ 10⁻³⁰, 4 holds with > 0, and `weight` ≤ 10⁶⁰. Then
   `weight_min` ≤ W′ ≤ `weight`·(1+10⁻¹²) + 2⁻⁴⁰.

Two things are **not** concluded. `weight_min_radial` need not be a lower bound of the exact weight, only of h. And W′ ≤ `weight` without the small terms can be false if a single weight is below about 3·10⁻³¹⁵: there one step upwards in the radius is 2⁻¹⁰⁷⁴, and relative to such a weight this is more than the factors G pay. (Example, worked with exact fractions and every rounding: radial (10²⁸⁶, 0, 2⁻¹¹⁰·10²⁸⁶), angular (2·10⁻³¹⁵, 0, 10⁻³²⁰); then W′ = `weight`·(1+1.5·10⁻⁹).) Only the product of the weights is tested, so this case is not excluded. No user needs the sharper form: they use W′ ≤ about 10⁶⁰. A lower limit for each single weight is not tested either, only for the product; by item 5 no user needs it.

**Computes.** For a ball: up = RN(max RN(RN(|h|+|l|)+r)·G) and low = RN(min RN(RN(h−|l|)−r)/G). `weight_min` = RN(RN(low_t·low_x)/G), `weight` = RN(RN(up_t·up_x)·G) with the minima and maxima over all cells. `coefficient`, `r_max` and `r_inv` get one factor G. `inverse_q` = 2/((1−a)(1−ξ)), rounded.

**Why.**
- *Up.* The two sums lose a factor ≥ (1−u)²; tiny sums are exact. G pays, and for tiny numbers RN(G·y) ≥ y.
- *q.* 1−x = (1−a)(1−ξ′) at a node of the last cell, with ξ′ ≤ ξ for a rule with fewer nodes (the zeros of P_N and P_(N+1) separate each other, DLMF 18.2(vi)); elsewhere 1−x ≥ 1−a. And q ≥ 1−x. For N ≤ 100 one has 1−ξ ≥ 1/(N(N+1)) ≥ 1/10100 (Lean asks 1/40401): let x = 2ξ−1; as P_N(1) = 1 and |P_N′| ≤ N(N+1)/2 on [−1,1], 0 = P_N(x) ≥ 1−(1−x)N(N+1)/2. So the error 10⁻¹⁵ is small and the factor 2 pays.
- *Low.* RN(h−|l|) ≤ h, then y = RN(·−r) ≤ h because r ≥ 0. The division keeps the sign, and for y > 0 one has RN(y/G) ≤ y.
- *W′ from below.* a₀+a₁ is h_t·h_x with an error ≤ 6u; the factor UP is larger, and `weight_min` ≤ h_t·h_x(1+2u)/G.
- *W′ from above.* The radius formula (`arith/kernels/balls.cuh:118-133`) rounds upwards. Its relative errors are a few u. Its absolute losses are ≤ 2⁻¹⁰⁷⁴ times a factor ≤ 2¹⁰²⁴, plus 2⁻¹⁰⁰⁰. ∎

**Used by.** `_adjoint_sizes` (:352). Item 4 is used by `Audit/adjoint/norms.md` (the first number of each weight ball is ≥ 0).

**Open.** Nothing.

## `check_factor_sizes` (lines 233-247)

**Assumes.** x is a result of `factor_sizes`; m is an integer, β a finite double, `kappa_bound` a fraction ≥ 0. *Caller: :366-367. κ_b ≥ 0 and κ_b ≥ Σ|dβ_i|r_i: test `adjoint/adjoint_stage.py:186-188`.*

**Concludes.** No returned value. If the call ends:

| quantity | limit |
|---|---|
| least radial and least angular weight (item 4 above) | > 0 |
| `weight_min`, `weight` | ≥ 10⁻³⁰, ≤ 10⁶⁰ |
| nodes in a cell, cells, all nodes | ≤ 10⁴ (so N ≤ 100), ≤ 10⁵, ≤ 10⁹ |
| table entries, coefficients | ≤ 4·10¹⁹, ≤ 10⁴ |
| R, 1/R, 1/q at the nodes | ≤ 10¹⁴, ≤ 10⁴, ≤ 10⁸ |
| keys of the grid, size of an index, fields | ≤ 2000, ≤ 100, ≤ 1000 |
| m, \|β\| + κ_b | ≤ 50, ≤ 49 (exact) |

Infinity and "not a number" fail each line. There are no branches.

**Computes.** Comparisons of doubles with rounded limits. RN(10⁻³⁰) is above 10⁻³⁰ and RN(10⁶⁰) is below 10⁶⁰, so both are on the safe side; the other limits are exact.

**Why.** Read off. ∎

**Used by.** `_adjoint_sizes` (:366), for the grids of the stages adjoint and norms. The stored numbers are compared again as fractions, except the last line of the table (`checks/side_conditions.py:108-138`). Pages that rest on it:
- `Audit/adjoint/adjoint_defect.md`: `plan_cell`, conclusion 7 (100 nodes in one direction limit the degrees and exponents); `cell_bounds`, Why (m), the lost small numbers (tables, coefficients, weights, cells, nodes, |β|+κ_b, m); `dual_norm_bounds` (cells, κ_b).
- `Audit/adjoint/norms.md`.
- `Audit/holds/enclosures.md`, for the generators: (D6), the exponent of 1−t is ≤ 100, through conclusion 7 of `plan_cell`; (D7), the keys are ≤ 100 in size (:244).

The stages defect, second model and projected defect have other grids; this test says nothing about them.

**Open.** Nothing.

## `check_adjoint_parameters` (lines 250-260)

It returns nothing. If the call ends: each held coupling c_jl has |c_jl| ≤ 1000; 10⁻¹² ≤ ρ_i ≤ 1 and 10⁻¹² ≤ r_i ≤ 1; r_i² ≤ 1000ρ_i; at most 1000 directions. The tests of ρ and r are exact. The couplings are doubles, each the nearest to the exact number in the file (`data/read.py:772`), so the exact ones are ≤ 1000(1+u). *Caller: :369 with the parameters of the run.* The two lists ρ and r have the same length k (test `data/read.py:1159`); otherwise the pairs beyond the shorter list would not be tested. Python's maximum can overlook a "not a number" that is not in the first place. *Caller:* the couplings are finite, because they are made from exact fractions (`data/read.py:772-780`). An empty list stops with an error. The pages of `adjoint/adjoint_defect.py` and `adjoint/norms.py` use the limits: ρ_i ≤ 1 in `cell_bounds`, Why (m), and r_i² ≤ 1000ρ_i and at most 1000 directions in `dual_norm_bounds`.

## `defect_bounds` (lines 271-287)

(A different function with the same name stands in `defect/defect.py:113`; it computes the bounds. This one only picks them.)
It returns, from the summary of the stage defect, the list of all upper bounds and all radii, each with its place and exact value. For the pairings `pair_F0`, `pair_Fe`, `pair_b` it takes the second number of each pair [middle, radius], and for `m2` that of the pair in the third place of each entry. The middles are left out: a small middle is no bound. All other keys are taken whole, except four that hold counts and marks (:267). The places agree with what the stage writes (*caller* :315; `defect/defect.py:163-175`, `defect/defect.py:262-276`, `defect/defect.py:538-540`). The one lower bound, `gradW_lower`, is taken too, with its modulus. A key that is new would be taken whole, so nothing can be missed without notice. The caller uses: no bound and no radius of that summary is missing.

## `_round_off` (lines 294-321)

**Assumes.**
- The stages defect and second model have finished, and their files are those of this run. *Caller: the driver starts the stage after them (`driver/stages.py:76`) and tests the units that were read (`driver/worker.py:390-391`).*
- The names of the fields are those of the data folder. *Test `data/read.py:787-798`.*

**Concludes.** The unit `round_off` is written only if all of this holds:
1. The conclusions of `field_data_size` for the state, the second model and all tangents, forces and adjoints. Generators and potentials are not among them, although the stage adjoint uses them. `_adjoint_sizes` covers their keys, coefficients and the values of their tables on the grid of that stage. Nothing in this file limits their meshes, and the limits 48 and 4 for degrees and exponents are not supplied for them. A weaker limit follows from :238 (page `adjoint/adjoint_defect.md`, `plan_cell`, conclusion 7). That test is made in the other unit, `adjoint_sizes`, so the limit holds in a run in which the whole stage has a result. Take a scalar of a generator, of a potential or of its pressure, and a cell where it has a coefficient that is not 0. With its degrees g in t and h in x there, the exponents e₀, e₁ of t and 1−t and the exponents b₁, b₂ of x and q: g+e₀+e₁ ≤ 100 and h+b₁+2b₂ ≤ 99. The generators are used in the stage holds too (`holds/stage.py:16`, `holds/enclosures.py:121`). That stage needs a limit for their exponent of 1−t; by the same conclusion it is ≤ 100 for each scalar that has a coefficient not equal to 0 on some cell. For a scalar with only zero coefficients nothing is said; such a scalar is 0.
2. In the passes C, T, Q and L of the stage defect every accumulated radius of a pairing is ≥ 10⁻³⁰(1−9u). The other passes form no pairings. (Pass D stores only an error of weights there, `orbit/box.py:1134-1145`.)
3. sup|U_i| ≤ 10¹⁰ for each tangent.
4. Each bound and radius in the summaries of the stages defect and second model is 0 or lies between 10⁻¹⁰⁰ and 10¹⁰⁰.
5. The conclusions of `check_rule_parameters`.

The returned dictionary (largest coefficient, number of files, smallest radii, counts) is only recorded.

**Computes.** Calls of the functions above; nothing else is rounded.

**Why.** Each item is the conclusion of the function that is called, for the arguments read off above. ∎

*Lost small numbers in the lengths of rows.* One estimate for the stage defect rests on this function; it stands on the page `Common/Lengths.md` (`LIMITS.md`, section 5). It is about small numbers that are lost in the lengths of rows (`orbit/box.py:547-557`). It matters only in a call in which one of the two rows is *tiny*: its error length plus 1.01·n·u times its length is below 2·10⁻¹⁴⁹, but the row is not exactly 0. In all other calls the radius pays the loss itself, however long the rows are (page `orbit/box.md`, `add_pairing`, Why, 3 to 5). No line excludes tiny rows. A call with a tiny row loses at most 3.1·10⁻¹⁵⁷·L, where L is the larger of the length and the error length of the *other* row. One entry gets fewer than 1.84·10¹¹ calls; this is counted on that page. So the loss is paid if L ≤ 10⁹⁸. The page `Common/Lengths.md` shows L ≤ 6·10⁹² by hand, from conclusions 1 and 5 and from tests in other files. One of these runs after `final` (`checks/side_conditions.py:632-637`), so the bound holds in a run that ended with PASS. It uses two library facts, L4 in a weak form and L5 (`Common/Assumptions.md`, section 8; source of FLINT 3.6.0 and of PyTorch 2.9.1).

*Conclusion 4 alone would not be enough.* The recorded norms are ≤ 10¹⁰⁰, but the rows of F in these pairings carry no weight, and the norms do.

*Which numbers it concerns.* Only the five tables of pairings with the adjoint fields: `pair_F0`, `pair_Fe`, `pair_b`, `m2` and the table for κ. It does not concern
- the Gram matrices: there conclusion 4 is enough. Their lengths are at most about `F_tangent`, and this number is ≤ 10¹⁰⁰ by :151-158, called at :315 (page `orbit/box.md`, `cell_tangent`, Why);
- the L³ numbers: they lose nothing (page `defect/defect.md`, `_sweep_part`, conclusion 6).

*The cut-off χ plays no part in it.* These five tables are formed only on rings where χ = 0 (`orbit/box.py:265, 658, 812, 1009`), and there the formulas contain the exact 0 in place of χ and its derivatives (`orbit/defect_program.py:91-95`). The stage adjoint needs no tested limit for these derivatives either; see `merge`, Why.

*Three sizes that no line tests are not used by this estimate:*
- *At most 100 scalars of a field with the same key and the same name.* In its place stands 682, from the CUDA limit for the arguments of a kernel; the memory of the card alone would also do. The state file that was looked at has 2.
- *Relative errors of the interpolated weights with (1+e_t)(1+e_x) ≤ 1001 in each cell.* The tests do not give this number: for a coarse mesh that they allow, the formula of the program gives e_t ≈ 1.7·10⁶. In its place stands e_x = 0 and e_t ≤ 7.2·10¹⁰, from the interpolation theorem that the program uses. (The program tests that the errors are finite and ≥ 0, `orbit/cell_grid.py:298-299`. The stored number `weight_error` of the passes C, T, Q, L shows the true size for a run.)
- *Error lengths of at most 10⁹⁸.* They are derived together with the lengths.

**Used by.** `run` (:377), stage `ranges`. The hand estimates for the stages defect and second model rest on 1 to 5: that no intermediate number overflows, and that lost small numbers cost less than the spare factors.

**Open.** Nothing.

## `_adjoint_sizes` (lines 324-370)

**Assumes.**
- `prepare` of the two files builds the grid, runs through all busy cells once in the listing mode and then computes the listed tables. Every table, weight rule and node list that the real calculation uses is on that list (shown under Why, 1 and 2; only the longer rules named below are missing). *Caller: `adjoint/adjoint_defect.py:582-619` with :340-344 there; `adjoint/norms.py:260-292` with :196-200 there. The listing goes through the same weights and the same sides as the calculation, and `orbit/defect_program.py:358-396` lists the tables and the radial nodes of each group of keys.*
- The grid is the one of the stage. *Caller: the fields come from the same two `inputs` functions (`adjoint/adjoint_stage.py:51-99`, `adjoint/norms_stage.py:27-64`).* What differs:
  - radii r_i and slopes dβ_i are replaced by 1 (:336). `prepare` does not read them when `kappa_bound` and `rho` are given, as here (`adjoint/adjoint_defect.py:591-596`, `adjoint/norms.py:269-273`);
  - one part in place of 16, so all cells are built;
  - the default 8 for the nodes of the weight interpolation, equal to `NODES_PER_WORKER` (`adjoint/adjoint_stage.py:22`);
  - no second calculation. In the stage adjoint every 97th busy cell of a part, and each busy corner of the grid, is calculated again with 3 more nodes (`adjoint/adjoint_defect.py:614-617`; the stage norms has no second calculation). Those longer rules are not measured here. Their results are only compared with the first ones and never used in a bound (`adjoint/adjoint_defect.py:640-652`);
  - the switch for low words on the card is not set here (`adjoint/adjoint_stage.py:25-28`). It changes only kernels, and the tables, weights and nodes come from Arb.
- This unit computes the tables, weights and nodes again, in another process. The same functions get the same arguments. *On the same machine with the same libraries they give the same doubles, otherwise the same or neighbouring doubles (for tables relative to the largest number): `Audit/Common/Assumptions.md`, section 8, N8; source of FLINT 3.6.0, and L4. So a factor tested here differs by at most 2u, relative, from that of the stage.*
- `host[3]` of a family of basis functions is the array of coefficients that is sent to the card. *Contract of `ScalarFamily.from_entry`, conclusion 1, page `orbit/families.md` (`orbit/families.py:79-89`).*
- The coefficients are finite. *Test `data/read.py:294-295`, for each family of each field.* So the maximum at :349 is taken over finite numbers.
- PyTorch's modulus of a complex number on the processor has a relative error ≤ 9·10⁻¹⁰. *`Audit/Common/Assumptions.md`, section 8, N21 (≤ 5.1u); source of PyTorch 2.9.1 with the documents of SLEEF and of the GNU C library.*
- The stage `ranges` uses the same data as the two stages. *Test: `final.py:283-323` compares the digests of all files read.*

**Concludes.** The unit `adjoint_sizes` is written only if, for the grid of the stage adjoint and for that of the stage norms, all limits in the table of `check_factor_sizes` hold, with the meaning given in `factor_sizes`, for **all** cells with a plan (on the others the stages sum nothing); and if the limits of `check_adjoint_parameters` hold. The fields are: for adjoint the centre, tangents, adjoints, generators, potentials and their pressures; for norms the centre, tangents (with the second model if `M_route` is S0), adjoints and forces. Pressures of the other fields are not used there. "All keys" are the keys of all these fields together, partners included.
The output is a dictionary with the entries `adjoint` and `norms`, each the result of `factor_sizes`. `checks/side_conditions.py:119-121` needs exactly these two.

**Computes.** The largest modulus of a coefficient, rounded; the largest number of nodes, exact; then `factor_sizes`. Families without coefficients are left out (:349); they add nothing to a field.

**Why.**
1. *Same grid, same plans.* `prepare` forms the grid from the fields, χ, the ratio 1.5 and the two numbers of nodes 8 and 4. All of these are the same here and in the stage. So are the numbers of the keys (`number_keys`) and the bound for κ, which is read from `kappa_bound` in both `inputs`. `plan_cell` of both files reads the fields, w₀, `n_sharp` and the grid, but not r_i, ρ_i or dβ_i. So each cell gets the same plan and the same number of nodes N₀×N₁. The number `extra` is 0 in both. With one part the owner of every group of cells is part 0, so here all cells with a plan are listed. In the stage each cell belongs to exactly one part (*test* `cover`), so the lists of the 16 parts together are the list here, apart from the longer rules.
2. *What can be on the list.* There are four kinds of jobs, asked for at five lines only: the two weight rules (`CellGrid.weights`, `orbit/cell_grid.py:289, 293`), a table of basis functions (`CellGrid.table`, :183 there), and the values at the radial nodes (`node_ball`, :241 there, and `evaluate_batch`, `orbit/defect_program.py:394`). The calculation asks for the same ones as the listing mode:
   - *Weights.* `grid.weights` is called only in the first line of `cell_bounds` (:340) and `cell_norms` (:196). This line stands before the branch for the listing mode, so both ways run it, with the same degrees, the same N and `signed` = 0.
   - *Tables.* The listing mode calls `slot_values` for each side of the plan: base state, tangents, adjoints, pins, potentials and pressures in the first file, tangents, test fields and base state in the second. The calculation takes amplitudes only from these sides. It may restrict the list of fields or of slots, but it uses the same groups of the same plan. The name of a table consists of the axis, the space, the exponents, the cell and N. It contains no field, no slot and no κ. So each table of the calculation has a name on the list. `centre_amplitudes` changes only the ball of κ, and this is no job.
   - *Radial nodes.* In the listing mode `evaluate_batch` asks for them for each group of keys. A cell with a plan has at least one slot, hence at least one group. The name (cell, N₀, L₀, r_c, β) is the one that `node_ball` uses later.

   When the ring changes, `evaluate` empties the store `cache`, not the results of the jobs. The values of χ and its derivatives are no job; they are not measured here, and nobody needs that (see `merge`, Why). This shows the first assumption.
3. *What is read off.* A weight rule gives a pair, and its entry 0 is the array of balls. In the arguments of a weight rule, number 2 (counted from 0) is the number of nodes of this direction. So N is the largest number of nodes in one direction over all rules. A table has the same number of nodes as the weight rule of its cell. `value["r"][0]` are the first numbers of the balls of R. `keys` are all keys of the grid, and `fields` are all fields that were given to it. The coefficients of all families with n > 0 are looked at; by the assumption on the modulus `coefficient_max` ≥ (1−9·10⁻¹⁰)|c|, since the maximum and the change to a double are exact. These are the assumptions of `factor_sizes`.
4. The conclusions of `factor_sizes`, `check_factor_sizes` and `check_adjoint_parameters` then give the statement for each cell with a plan. On a cell without a plan the stages add nothing. By 1 and 2, and because the same arguments give the same doubles, the numbers tested here are those of the stages. ∎

The doubles of the other processes and the modulus on the processor are also named where the limits are used (page `adjoint/adjoint_defect.md`, `cell_bounds`, Assumes). There the loss is at most 10⁻³¹ and 10⁻²⁰ is paid, so a small difference in the doubles or in the modulus would do no harm.

**Used by.** `run` (:377), stage `ranges`. `checks/side_conditions.py:584` reads the result. The pages of `adjoint/adjoint_defect.py` and `adjoint/norms.py` rest on it.

**Open.** Nothing.

## `merge` (lines 380-384)

This is glue, but `final.py` reads a number that is written here. So it gets a contract.

**Assumes.** The two units are finished. *Test: a missing unit stops the reading (`driver/store.py` through :381), and the driver merges only complete stages (`driver/worker.py:390-391`).*

**Concludes.** The summary of the stage: the results of both units, `passed` = true, and `floor` = 10⁻²⁰ as an exact fraction. `floor` is a constant. It is **not** computed from the sizes, and no line here compares it with a loss.

**Computes.** Nothing.

**Why.** Read off. That the losses in these bounds are below 10⁻²⁰ is not shown by this file. The pages of the stages show it, starting from the limits tested here:
- *Stage adjoint* (by hand): each of the ten norms loses at most 2·10⁻³⁵ and `delta` at most 10⁻³¹ (page `adjoint/adjoint_defect.md`, `cell_bounds`, Why (m), and `dual_norm_bounds`).
- *Stage norms* (by hand): at most 10⁻²¹ (page `adjoint/norms.md`, `norm_bounds`).
- `gradU_L3`: nothing has to be added (page `defect/defect.md`, `defect_bounds`).

*The derivatives of the cut-off χ in the stage adjoint.* No line tests a limit for them, and none is needed. The knots of χ are doubles, and an inner knot occurs at most d−2 times, d the degree (tests `orbit/cell_grid.py:107-124`). This alone gives |t·χ′| ≤ d·2⁵³, and with 1−t ≤ 1 the same for |Dχ|, D = t(1−t)d/dt. That is enough for the 10⁻³¹ above. The second derivative does not enter. (Page `adjoint/adjoint_defect.md`, `cell_bounds`, Why (m).) ∎

**Used by.** `final.py:117, 267` tests `floor` ≤ 10⁻²⁰, which always holds. `final.py` has its own constant 10⁻²⁰ (`final.py:24`) and adds it to the bounds from the stages adjoint, norms and projected defect (`final.py:554, 569-573, 586`), so that they cover lost small numbers. It also adds it to sums that contain numbers of the stages defect and second model (`final.py:557-558, 588, 590, 645, 651, 656`). `checks/clauses.py:233, 354` uses the constant of `final.py`.

**Open.**
- **[warning]** *Projected defect.* This file tests nothing about its weights or its grid. This data keeps the limit on its largest weight and the condition on its mesh (page `defect/projected.md`, `projected_bound`, Open; `LIMITS.md`, rows 28 and 34).

## Other functions

| function | lines | what it is |
|---|---|---|
| `_check_mesh` | 45-61 | part of `field_data_size` (items 5 to 7) |
| `_largest_modulus` | 64-65 | part of `field_data_size`: largest modulus of a real array, 0 if it is empty |
| `_is_number` | 114-130 | part of `recorded_numbers`: decides whether an entry is a number |
| `upper` | 182-185 | part of `factor_sizes`: rounded max of \|h\|+\|l\|+r |
| `lower` | 188-191 | part of `factor_sizes`: rounded min of h−\|l\|−r |
| `_low` | 194-195 | part of `factor_sizes`: `lower` divided by G |
| `_up` | 198-199 | part of `factor_sizes`: `upper` times G |
| `units` | 290-291 | glue: the names of the two units |
| `values_of` (inside `_adjoint_sizes`) | 339-340 | part of `_adjoint_sizes`: the computed results of one kind of job |
| `run` | 376-377 | glue: calls the unit and stores its result |
