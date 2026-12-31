# orbit/box.py

The box is the set of fields W(q) = W₀ + Σ qᵢWᵢ. Put into the profile equation, W(q) leaves the residual F₀ + Σ_{a≥2} κᵃA₀⁽ᵃ⁾ + Σ qᵢFᵢ + Σᵢ Σ_{a≥1} qᵢκᵃAᵢ⁽ᵃ⁾ + (terms with two factors q), κ = Σ dβᵢqᵢ. This file forms, cell by cell on the card, L² norms and pairings of these pieces: passes C (F₀, A₀⁽ᵃ⁾), T (Fᵢ, Aᵢ⁽ᵃ⁾), Q (two factors q), and L, N, D (pairings with test fields ζⱼ, norms, curls). The results go through `sweep` and `join_parts` to `defect/defect.py:113-276` and from there to `final.py`; helper functions are also used in `orbit/suprema.py` and `adjoint/`.
**Fields.** t = R/(L0+R), x = cos θ in [0,1], q̂ = 1−x² (named q in the source; it is not the vector q of the box). A *cell* is a rectangle in (t, x), a *ring* all cells with one t-interval; a ring is *inner* if the cut-off χ is 0 on it. A field is Σ_j mult_j·Re(z_j(t,x)·e^{ij·a}) with whole-number pairs j (*keys*), a on the torus, mult₀ = 1, else mult_j = 2. *Slots:* 0-2 velocity, 3-5 R·curl, 12-14 the linear part of the equation; components 1 and 2 stand without a factor √q̂, so |v|² = v₁² + q̂(v₂²+v₃²). A *power* is a tuple: −1 is a factor κ, 0 a factor qᵢ.
**Rules.** The integral ∫G is over the cell with R² dR dx, and the mean over the torus. A *degree tuple* is *valid* for G if G is a polynomial of the stated degrees in t and x, times the stated powers of t, 1−t, 1−x, 1+x and of 1/d(t), d(t) = L0²t²+r_c²(1−t)². Weights W⁺ satisfy ΣW⁺G ≥ ∫G for G ≥ 0, weights W° satisfy |ΣW°G − ∫G| ≤ E·∫|G|, for each G with the tuple (`orbit/cell_grid.py:280-300`).
**Numbers.** `Audit/Common/Words.md` holds: u, η, RN, "encloses" and "small" (section 2), the loss of very small numbers (section 3), the suppliers (section 4). A *ball* is (h, l, r). `Assumptions.md` means `Audit/Common/Assumptions.md`. In a sum or product made by a kernel, l is not finite if h is not (`arith/kernels/balls.cuh:14-39`, `arith/kernels/exact_arith.cuh:33-50`). A line number without a file belongs to this file.
**Common suppliers.** Low words are kept (`defect/defect.py:497`). The matrix product `@` on the card is the program's own chain of fused steps, with the error bound (P) of `arith/fma_products.py:126-128` (`driver/stages.py:70-75`, `driver/worker.py:189-191`); that `@` reaches this chain is `Assumptions.md`, section 8, L15. `orbit/`, `defect/` and `adjoint/` make no second stream, so no bit of the fault word is lost; it is read at `orbit/torus.py:145` (from :926) and at :1187. No range monitor runs in these stages, so losses of very small numbers stand in the conclusions.
**State.** No proof is outstanding on this page; the functions that only plan have a short contract. The lengths of the rows in `add_pairing` are at most 10⁹⁶ (`Common.Lengths.rows`, page `Common/Lengths.md`; `LIMITS.md`, section 5). Settled by sources: the radii of Arb's tables, which that bound uses (L4), the modulus, the maximum, `clamp`, the quotient by a number and the Euclidean length on the card (`Assumptions.md`, section 8, L1, L4, L5, L6), and of other pages L10, L15 and the repeated place in `evaluate_batch` (N16; page `orbit/defect_program.md`). The copy to the card rests on documents (L12; their limits: page `orbit/cell_grid.md`, `on_card`).
**Second reading.** The newest parts, `select_field`, `pairing_buffers`, `node_chunks` and the row `rounded_rule` in the last table, were read a second time on 29 December 2026: against the source and all callers, the arguments done again. No error was found. This reading did not cover the other sections, and no program was run.

## `require_float64_products` (lines 34-56)

**Assumes.**
- Nothing about an input; there is none.
- NumPy multiplies the two matrices of whole numbers exactly. *Specification: 64-bit whole numbers; all sums are at most 2⁵³.*
- Copying to the card and back changes no number. *To the card: `on_card` (`orbit/cell_grid.py:27-29`), `Assumptions.md`, section 8, L12, by documents. A copy that came too late would here make a test fail or would test other numbers; it says nothing about later copies. Back: specification, PyTorch; this copy waits.*
- The settings that are read do not change after the call. *Caller: `driver/worker.py:139-142` and `driver/worker.py:187-188` touch them, both before the stage starts. The only other place is `checks/selftest_stage.py:1454-1465`, in another stage and so in another process. Line 142 there sets one of the forbidden names, but only for stages with the environment "count"; the stages that call this function have "plain" (`driver/stages.py:70-75`).*

**Concludes.** It returns nothing and changes nothing. If it returns, then at that moment:
1. No environment variable begins with one of five names that switch on emulated or shortened products; the switch for 32-bit arithmetic is off; the precision for 32-bit products is the highest. *Test, :39-43.*
2. A 96×2048 matrix times a 2048×80 matrix of whole numbers in [−2²¹, 2²¹) came out exactly. *Test, :49.*
3. The row (1+2u, 2⁻²⁰⁰) times the diagonal matrix (1, 1+2u) came out exactly. So 2⁻²⁰⁰ was not set to 0 and not rounded to fewer digits. *Test, :56.*

A value that is not a number fails each comparison. If a test fails, the stage stops without a result.

**What it does not say.** Points 2 and 3 are samples of two shapes. They give no error bound for another product. That bound is (P), a statement about the kernel itself. The first sample takes the branch of the kernel with 8 pieces, the second the branch with one piece. Complex products are not sampled here, but in `known_answer_fp64` (`arith/fma_products.py:178-189`).

**Computes.** The two products above, and their comparison with the exact values.

**Why.** Each partial sum of whole numbers in point 2 is at most 2048·2⁴² = 2⁵³ in size, so with double arithmetic every order of summation is exact. Sums of the usual size 2⁴⁶ show arithmetic with 24 binary digits. Point 3 needs all 53 digits, so it also shows arithmetic with 48. Its exact values are doubles.

**Used by.** `sweep` (:883), so all passes of `defect/defect.py:464` and both sweeps of `adjoint/second_model.py:170, 210`; `defect/projected_stage.py:69`; `adjoint/norms_stage.py:76`; `adjoint/adjoint_stage.py:111`.

**Open.** Nothing.

## `plan_families` (lines 59-77)

It computes with whole numbers only. Several contracts rest on it, so it is written like one.

**Assumes.**
- The grid stands on a cell, and the keys are numbered. *Caller: `sweep` (:886, :889); for `adjoint/norms.py:74` the function `prepare` (`adjoint/norms.py:268, 276`).*
- `cell_batches` returns groups of keys such that every coefficient that is not 0 on the cell belongs to exactly one group; a group is marked "velocity" or it has only the pressure. *Conclusions 1 and 2 of `cell_batches` (`orbit/defect_program.py:313-355`). If an active velocity key is missing, the test `orbit/defect_program.py:384-385` stops the later evaluation. For the pressure there is no test.*
- `slot_program` returns for each group the list of (slot, power, formula) that are not formally 0. `slot_degrees` returns a valid tuple for each, and `join_degrees` a tuple that is valid for both arguments. *Contracts of these functions: `orbit/defect_program.py:218-236`, `orbit/defect_program.py:239-265`, `orbit/polynomials.py:88-104`.*

**Concludes.** One output, a dictionary; besides, only the grid's tables of remembered results and the common table `PROGRAMS` get new entries.
1. `key_groups` and `programs`: the groups, those with velocity first, and the program of each.
2. `slot_deg`: a tuple for each (slot, power) that is not formally 0 in some group. It is valid for this component of **each** field in the list and each key. A component without entry is exactly 0 on the cell for all fields.
3. `vel_keys` and `all_keys`: the numbers of the keys, of the velocity groups and of all groups, in the order of the groups. So `vel_keys` is the beginning of `all_keys`. A position counted by `slot_values` (:83-88) is right in both lists. No key occurs twice.
4. `vel_jmax`, `all_jmax`: the largest |j₁| and |j₂| in these lists; 0 for an empty list.
5. `n_fields`: the length of the list of fields.
6. Slots below 12, and all slots that contain κ on an inner ring, come only from velocity groups. (The pressure enters slots 12-14 only, `orbit/defect_program.py:209-212`. On an inner ring κ occurs only in the time derivative of the velocity, `orbit/defect_program.py:91-100, 153`.)

*Options.* `kind` chooses the slots, `mv` says how κ enters (absent, as a power, or as a ball); both are only passed on.

**Computes.** The lists above, by joining.

**Why.** Sorting keeps the order inside the two kinds, hence the beginning in 3. A key has j₁+j₂ ≠ 0 or = 0, and that decides which of the two families of groups it is in (`data/read.py:388`); inside one family the masks for velocity and "pressure only" are disjoint (`orbit/defect_program.py:339-341`). So no key occurs twice.

**Used by.** :237-239, 265 (`plan_tangent`), 633, 659, 675 (`plan_quadratic`), 811, 815 (`plan_linear`), 963, 964, 1009 (`plan_centre`), 1106 (`plan_norms`), 1126 (`plan_curl`); `orbit/suprema.py:51, 152`; `adjoint/norms.py:74`; `adjoint/second_model.py:98`.

**Open.** Nothing here. The completeness of the groups for the pressure rests on the page of `orbit/defect_program.py` alone.

## `slot_values` (lines 80-89)

It only sorts results. All cell functions name it as supplier, so it has a short contract.

**Assumes.**
- p is made for the cell at which the grid stands. It has the groups, with the velocity groups first, the program of each group in the same order, and no key in two groups. *Contract of `plan_families`, conclusions 1 and 3; for the calls in `adjoint/adjoint_defect.py` (and `adjoint/norms.py`, where it uses the same plans) of `plan_slots`, `adjoint/adjoint_defect.py:175-203`, tested there at :199.* At :402-407 and `adjoint/adjoint_defect.py:220` the groups are copies with fewer fields; their keys, their order and the programs stay.
- `evaluate_batch` returns, for each formula of the program of a group, a ball array that encloses its values. *Contract of `evaluate_batch` (`orbit/defect_program.py:358-406`).*

**Concludes.** One output, a table: (slot, power of κ) → list of pieces (c₀, (h, l, r)). Nothing else is changed except the grid's stores.
1. Each array has the axes node (first t, then x), field, key. The balls enclose the amplitude of this slot, or the coefficient of this power of κ in it. If κ is a ball, this holds for each κ in it. Every radius is ≥ 2⁻¹⁰⁰⁰ or not finite (`evaluate_batch`, conclusion 3).
2. c₀ is the number of keys in the groups before. So column n of the piece belongs to the key at place c₀+n of `all_keys`. For a velocity group this is also the place in `vel_keys`. The pieces of one name do not overlap.
3. Outside the dry run, for a slot of the kind for which p was planned: a name that is not in the table, or a key that is in no piece of a name, means that this amplitude is 0 on the cell for all fields. A slot that does not belong to the kind is also missing (for example 12 to 14 with kind "v"); then nothing is claimed about it.
4. In the dry run the table is empty; only the tables that are needed have been noted.

**Computes.** Nothing. The balls are those of `evaluate_batch`, unchanged.

**Why.** c₀ grows by the number of keys of each group, in the order in which `plan_families` joins them (:74-75); the velocity groups come first (:61). No key is in two groups (first assumption). For 3: conclusion 2 of `plan_families`, conclusions 2 and 3 of `plan_slots`, and conclusion 1 of `cell_batches` for the keys.

*The places.* No line tests them; they rest on reading. The repeated place at `orbit/defect_program.py:387`, where coefficients outside the batch are written, is settled: `Assumptions.md`, section 8, N16; source of PyTorch 2.9.1. It concerns only batches with pressure, here kind "RL", :237, 238, 963.

**Used by.** :336, 350, 384, 407, 505, 692, 697, 721, 837, 1027, 1028, 1030, 1115, 1136; `orbit/suprema.py:71, 172`; `adjoint/adjoint_defect.py:220, 343`; `adjoint/norms.py:199`; `adjoint/second_model.py:115`.

**Open.** Nothing.

## `select_field` (lines 92-94)

Exact. It picks single fields out of the table of `slot_values`; `torus_samples` rests on it.

*Assumptions.* `values` is a table of `slot_values`, or a part of it. Its arrays have the axes node, field, key (*its conclusion 1*). Each name is (f, slot, power), with f the number of a field of this table. *Callers: f = 0 for the centre (:361, :1037), f below the number of fields for which the table was planned (:424-425 with :406, :704, :722).*

*Output.* A table with one item for each name: for each piece (c₀, (h, l, r)) of (slot, power) the piece (c₀, (h_f, l_f, r_f)) with the axes node, key. Here h_f holds the entries of h for the field f, and l_f, r_f in the same way. So each triple encloses what it enclosed before, and column n still belongs to the key at place c₀+n of `all_keys`. A slot or a field that is not in `values` stops the call with an error. Nothing is calculated or copied; the new arrays are views of the old ones, and no reader writes into them (`orbit/torus.py:96-116`).

**Used by.** :362, 429, 705, 723, 1040. **Open.** Nothing.

## `node_symbols` (lines 97-104)

**Assumes.**
- The grid stands on a cell with a slab of nt nodes in t and all nx nodes in x. *Callers: the cell functions, after `sweep` or their own stage has placed the grid.* The tables are there. *Callers: it is called only after the return for the dry run.*
- `CellGrid.node_ball` encloses x, q̂ and R at the exact nodes. *Its conclusions 1 and 2 (`orbit/cell_grid.py:208-249`).*

**Concludes.** One output, a table with three balls, for x, q̂ (named "q") and R (named "r"). Each is one column with nt·nx rows. Row (i, j) ↦ i·nx+j belongs to node i of the slab in t and node j in x. This is the order of `CellGrid.weights` (`orbit/cell_grid.py:300`) and of `evaluate_batch` (`orbit/defect_program.py:406`).

**Computes.** Nothing; numbers are only repeated and copied.

**Why.** The array (nt, nx, 1) is written out with the last axis fastest.

**Used by.** :342, 702, 840, 1035, 1118, 1139; `orbit/suprema.py:183`; `adjoint/norms.py:201`; `adjoint/adjoint_defect.py:350`; `adjoint/second_model.py:118`.

**Open.** Nothing of its own. Who uses only the high word needs a small radius: see `CellGrid.node_ball`, conclusion 3 (`Assumptions.md`, section 8, L4; a count in the source of FLINT 3.6.0).

## `weighted_square` (lines 138-144)

It returns the formula a₁² + q̂(a₂² + a₃²) for three formulas a₁, a₂, a₃ and the symbol q̂; terms with a = 0 are left out, and the result is the exact 0 if all three are 0. Nothing is rounded; rounding begins only when a kernel evaluates the formula. *Assumption:* the components belong to the frame in which the second and third basis vector carry the factor √q̂; then the formula is |a|². *Caller: :174, 176, 602, 610, 984 with the components of the residual or of the curl product, :585 and :586 with the slots 3-5 and 0-2, all in this frame (`orbit/torus.py:79-81`, `orbit/defect_program.py:146-171`).* The callers use: the formula is ≥ 0 at each point, equals the square of the length, and "exact 0" means that all components vanish.

## `tangent_program` (lines 147-191)

It handles formulas; no number is rounded. It decides **which** functions the pass T bounds, so it is written like a contract.

**Assumes.**
- `d0`, `d1`, `db_` contain every (slot, power) that is not 0 on the cell for the centre, the tangents and the forces. *Caller: `plan_tangent` (:241), with conclusion 2 of `plan_families`.*
- The slots have the meaning of the introduction, and `nonlinear_terms` with its last option returns slot₁₂₊ᵢ + (1/R)(R·curl v × v)ᵢ in the frame with √q̂. *Sections of `nonlinear_terms` (`orbit/torus.py:75-93`) and `DefectFormulas.slots` (`orbit/defect_program.py:156-215`).*
- On an inner ring κ occurs in the tangents only linearly, in the slots 12-14. *Test in `plan_tangent`, :252. If it fails, the stage stops.*
- `inner` is true exactly on inner rings. *Caller: :240.*

**Concludes.** One output, a dictionary, also kept in the table `PROGRAMS`. Take the residual of W₀ + qᵢWᵢ (one i) without the forces, as a polynomial in κ and qᵢ; on an inner ring the terms qᵢκ of the slots 12-14 are left out.
1. `g10`, `g10_slots`, `g10_kernel`: the components of A₀⁽¹⁾, the coefficient of κ¹qᵢ⁰, that are not formally 0; their numbers; a kernel that returns them as balls. The kernel is missing if there are none.
2. `e_rows`, `e_slots`: the components of
 Fᵢ = (coefficient of κ⁰qᵢ¹) + dβᵢ·A₀⁽¹⁾ + Σ_l λ_il·b_l
 that are not formally 0, and their numbers. dβᵢ stands as the symbol "co", A₀⁽¹⁾ as the symbols V(3, ·), the mixed force as V(2, ·).
3. `integrands`: for the power (0) the formula |Fᵢ|²; for each power (−1, …, −1, 0) with a ≥ 1 entries −1 the formula |Aᵢ⁽ᵃ⁾|². Always a ≤ 3: the slots 12-14 contain κ at most to the third power, the velocity to the first, the curl to the second (`orbit/defect_program.py:102-215`). On an inner ring there is no entry with a ≥ 1; the only such function there is Aᵢ⁽¹⁾, and `cell_tangent` sums it by Parseval. Squares that are formally 0 are missing.
4. `kernels`: for each integrand a kernel for the sum of "integrand times weight"; the one for (0) also returns the components of Fᵢ as balls.
5. `degree_cache`: an empty table, filled by `plan_tangent`.

*What is left out, and where it is.* Terms without qᵢ belong to pass C; its first power of κ is contained in Fᵢ through dβᵢ. Terms with qᵢ² belong to pass Q. On an inner ring the terms qᵢκ are summed by Parseval in `cell_tangent` (:412-422). Together this gives the expansion in the introduction.

**Computes.** Products and sums of formulas, sorted by powers.

**Why.** The power of a product is the sorted joint tuple, so "exactly one 0" (:173) means "exactly one factor qᵢ". The table key contains the three sets of slots and `inner`, and the result depends on nothing else. The word "tangent" keeps it apart from the other programs in the table.

**Used by.** `plan_tangent` (:241); through it `cell_tangent`.

**Open.** Nothing.

## `square_degree` (lines 207-209)

For a tuple d, a weight tuple c and a tuple s it returns 2d + c − 2s, entry by entry, in whole numbers. *Assumption:* d is valid for f, c for the weight, s for the divisor. *Caller:* :255 (slots 12-14 of the tangents, weight 1 or q̂), :1109 (test fields and forces, weight 1 or q̂), :1129 (slots 3-5, weight 1 or q̂, divisor R); d comes from `plan_families`, the tuples of q̂ and R from the table at `orbit/defect_program.py:39-48`. *Used:* the result is valid for |f|²·(weight)/(divisor)². This holds because degrees and exponents add in a product, and because real and imaginary part of f have the tuple of f. R has the exponents 1 at t and −1 at 1−t and no degree, so dividing by R² subtracts twice its tuple.

## `tested_degree` (lines 212-215)

It returns, in whole numbers, `test_deg` + (the join of the tuples of all components of all test fields) + (2 in the degree in x). *Assumptions:* `test_deg` is valid for each component of the row F (*caller: :267 with the join at :248, :661 with the join at :652, :1011 with the join at :1002*); the tuples of the test fields are valid (*`plan_families`*); there is at least one (*caller: tested just before, at :266, 660, 1010; an empty list would raise an error*). *Used:* the result is valid for F₁ζ₁, q̂F₂ζ₂ and q̂F₃ζ₃, so one set of weights W° serves the whole product F·ζ. The 2 stands for q̂ = 1−x², a polynomial of degree 2 in x; for the first component it is more than needed.

## `widen_torus` (lines 218-220)

Whole numbers; two contracts name this function as supplier, so it has the full form.

**Assumes.**
- The row F that is paired has only keys with |j| ≤ `times`·v in each of the two directions, and the test fields only keys with |j| ≤ z. *Caller: :268 (v = `kmax_v`, see `plan_tangent`), :662 (`times` = 2: the row is a product of two velocity fields), :1012 (v = `jmax` of `plan_centre`); z is `all_jmax` of the test fields.*
- The numbers do not leave the range of 64-bit whole numbers. *Data check `defect/ranges.py:80`: all indices are at most 100.*

**Concludes.** The output is a pair of whole numbers N. In each direction N is at least the given number, N > `times`·v + z, and N > 2z. Hence, with N equally spaced samples in each direction:
1. The mean over the samples of F·e^{±ij·a}, |j| ≤ z, is the mean over the torus.
2. The test keys are different modulo N, so their harmonics are orthonormal over the samples.

**Computes.** max(n, `times`·v + z + 1, 2z + 1) in each direction.

**Why.** A harmonic with index m ≠ 0, |m| < N, has mean 0 over N samples. In 1 the index is at most `times`·v + z, in 2 at most 2z.

**Used by.** `plan_tangent` (:268), `plan_quadratic` (:662), `plan_centre` (:1012). The function `test_field_analysis` tests N > 2z again (:503-504). In pass Q, :727 also tests N > 2v + z again. For the calls :268 and :1012 no line tests N > v + z again.

**Open.** Nothing.

## `forcing_mix` (lines 227-231)

**Assumes.**
- `lam` is a matrix of balls that encloses λ, one row for each result, one column for each force. *Caller: `defect/defect.py:435, 437` (k rows) for :385, and `defect/defect.py:430, 432` (one row λ⁰) for :1047. The second call does not run in a certified run: `final.py:263` demands λ⁰ = 0, and then `defect/defect.py:431` plans no forces. The balls come from `rational_to_ball` and are tested by `Ball.from_data` (`defect/defect.py:361-364`, `arith/balls.py:278-283`): finite, |l| ≤ RN(u|h|), r ≥ 0. The number of rows of λ is tested at `defect/defect.py:532`.*
- `parts` are three arrays (nodes, forces, keys) that enclose the amplitudes of b_l. *Caller: `slot_values` of the forces, conclusions 1 and 2. As results of a kernel they have small low words (`arith/balls.py:634-674`).*
- In both factors the low words are small (`Audit/Common/Words.md`, section 2); |l| ≤ 2u|h| is not enough. The one-pass product needs this, and its own test (`arith/balls.py:1018`) gives only 2u|h|. *For λ: contract of `rational_to_ball` (`arith/balls.py:203-220`), which concludes |l| ≤ u|h|; the test `arith/balls.py:280` alone would not do near 0. For b_l: contract of `FusedKernel.run`.*
- `n_act` is the number of forces; `shape` has as many entries as the result. *Caller: both calls pass the length of the list of forces, and (tangents, nodes, −1) or (nodes, −1). Wrong numbers raise an error in `view` or `reshape`, or fail the test of the inner lengths.*
- Fewer than 2048 forces and fewer than 262144 rows. *Test `arith/balls.py:1034`.*
- The fault word is read before the result is used. *Caller: `orbit/torus.py:145` and :1187. One stream.*

**Concludes.** One output, three arrays (h, l, r) of the given shape. `parts` is not changed. If bit 32 of the fault word is not set, each entry encloses Σ_l λ_il·b_l at that node and key. A term with λ_il exactly 0 and radius 0 is skipped, whatever stands in b_l; this is right, because the term is 0. Any other infinite radius gives a radius that is not finite, and then nothing is claimed. The memory of the result is new.

**Computes.** The exact object is the matrix product of λ with the matrix (forces) × (nodes and keys). It is formed by `short_product` in one pass: products and sums in double-double, and one radius for each entry, rounded upwards. This is the only place of the program that asks for this way.

**Why.** Exchanging axes and gluing nodes and keys only renames the entries. The rest is the contract of `short_product`.

**Used by.** `cell_tangent` (:385); `cell_centre` (:1047), only if λ⁰ ≠ 0, so never in a certified run (`final.py:263`).

**In Lean.** `orbit.box.forcing_mix.contract` (`Audit/Common/ForcingMix.lean`): the enclosure, from the contract of the one-pass kernel; the model lays the forces out as the program does, one row each. `forcing_mix.mixEncloses` gives from it the hypothesis `MixEncloses` of `cell_centre`, for one row of λ, one call for each force component and block of nodes as line 1047 makes them; that the slot values of a force are the amplitudes B is the hypothesis there.

**Open.** Nothing.

## `plan_tangent` (lines 234-274)

Whole numbers and formulas only. A wrong degree or a torus that is too small would make the bounds of pass T false, and only samples would notice it. So it has the full form.

**Assumes.**
- The grid stands on a cell; the fields and the forces are those of the pass. *Caller: `defect/defect.py:436`, through :889.*
- The forces are 0 beyond R_m. *Test in the caller, `defect/defect.py:424-425`: otherwise the stage stops.*
- `mv` is true exactly if some dβᵢ is given; κ then enters as powers. *Caller: `defect/defect.py:397, 436`.*
- `plan_families` (59-77) and `tangent_program` (147-191) keep their contracts.
- `count_degree` returns a valid tuple for a formula if the tuples of its leaves are valid. *Contract of `count_degree`, `orbit/polynomials.py:109-137`.*
- `weight_rule` returns the degrees needed in t and in x. *Contract of `weight_rule`, `orbit/cell_grid.py:256-278`.*

**Concludes.** The output is "nothing" or a dictionary. The tables of remembered results are extended.
1. *Nothing* is returned only if all Fᵢ and Aᵢ⁽ᵃ⁾ are formally 0 on the cell. The certified run does not go on with it: `defect/defect.py:378-382` demands a plan for every cell and stops otherwise.
2. `base`, `tangents`, `forcing`, `tests`: the results of `plan_families` for W₀, the Wᵢ, the b_l and the ζⱼ. `tests` is empty beyond R_m and if there are no test fields. `prog` is the result of `tangent_program`.
3. *Degrees.* `int_deg` has a valid tuple, the same for all i:
 - for each power in `prog` the tuple of its integrand, also for the square of Σqᵢ·(row i);
 - under "par", on an inner ring with κ, a tuple for |z|² and for q̂|z|² for each coefficient z of κ in the slots 12, 13, 14;
 - under "z" a tuple for F·ζ. It is missing if the cell is not inner, if there are no test fields, if all ζⱼ are formally 0, or if all Fᵢ are.
4. *Torus.* With M = `kmax_v`, every row (each component of each Fᵢ and Aᵢ⁽ᵃ⁾) has only keys with |j| ≤ M in each direction. `torus` = (N₁, N₂) has N ≥ 2M+1. So the square of a row, and the product of two rows, are averaged exactly by the samples. If "z" is present, also N > M+z and N > 2z (`widen_torus`).
5. *Nodes.* `nodes` is long enough for all tuples of `int_deg`. The program tests this again when the weights are formed (`orbit/cell_grid.py:284-287`).
6. `cost` and `row_bytes` are positive numbers for sharing out the work and for cutting it into pieces. No bound depends on them.

**Computes.** M is the largest, in each direction, of: v_c + v_t (velocity of the centre times velocity of a tangent), v_c, all keys of the tangents, all keys of the forces; beyond R_m also 2v_c and all keys of the centre. Then N = 2M+1. The number of nodes is 4·⌊(⌊d/2⌋+4)/4⌋ for the needed degree d, hence at least ⌊d/2⌋+1.

**Why.** *Torus.* A row is a sum of: products of a velocity slot of the centre with one of a tangent (at most v_c+v_t); slots 12-14 of the tangents (all keys, with pressure); the mixed force; and dβᵢA₀⁽¹⁾. On an inner ring κ occurs in the centre only in the slots 12-14 of the velocity keys, so A₀⁽¹⁾ has at most v_c. Beyond R_m it also has products of two centre slots (2v_c) and the pressure (all keys of the centre). *Degrees.* The leaves V(0,·), V(1,·), V(2,·) have the tuples of `plan_families`, V(3,·) the tuple counted for A₀⁽¹⁾; dβᵢ is a constant. The tuple does not depend on i, because `plan_families` joins over all tangents. *Remembered degrees.* The key (:242) contains all slots with their tuples.

**Used by.** `defect/defect.py:436`, called at :889. The dictionary is used by `cell_tangent` and by `sweep` (:898, 905, 918-920, 936-937).

**Open.** Nothing here. *Remark:* for conclusions 3 and 4 there is no direct test. Every 97th cell and some cells of the first and last ring are computed again with 3 more nodes and 3 more samples in each direction, if the cell was not cut into slabs (:930-953). That is evidence, not a supplier.

## `constant_ball` (lines 278-281)

**Assumes.**
- v is a fraction. *Caller: :452, with dβᵢ = 2m·dₐ[i], made as a fraction at `defect/defect.py:396`, or the fraction 0.*
- `rational_to_ball` encloses v. *Its contract, `arith/balls.py:203-220`.*
- The copy to the card has the right numbers. *`on_card`, `orbit/cell_grid.py:27-29`; `Assumptions.md`, section 8, L12, by documents.*
- Nobody writes into the arrays that are kept. *Caller: :452 binds them to a kernel, which only reads its leaves.*
- All uses are on one card. *Caller: `defect` has one card for each unit (`driver/stages.py:70`).*

**Concludes.** One output, a ball of shape 1×1 on the card that encloses v, with |l| ≤ u|h|, h finite and r ≥ 0. *`rational_to_ball`; finite h, r ≥ 0 and |l| ≤ RN(u|h|) are tested again at `orbit/cell_grid.py:34-41`.* The same ball is returned for an equal fraction. For v = 0 it is (0, 0, 0). If v is too large for a double, there is no result.

**Computes.** (h, l, r) of `rational_to_ball`, copied into arrays with one entry.

**Why.** Copying changes no number. Equal fractions have equal values, so the table cannot confuse two numbers.

**Used by.** `cell_tangent` (:452), as the factor dβᵢ in Fᵢ.

**Open.** Nothing. The copy to the card (`on_card`) rests on documents: `Assumptions.md`, section 8, L12.

## `parseval_program` (lines 285-290)

**Assumes.**
- For each run: "a" encloses complex amplitudes z (nodes × keys), "c" the numbers mult_j, "w" the weights (one for each node). *Caller: :420, with results of a kernel, mult_j ∈ {1, 2} exact, and W⁺ or W⁺·q̂; :1095, the same with the weights of `cell_norms` (:1120) or `cell_curl` (:1145).*
- No key occurs twice, and never both j and −j ≠ 0. *`plan_families`, conclusion 3; `_half_families` (`data/read.py:368-441`), conclusions 1 and 2.*
- Whoever uses the sum tests that its rows are finite. *Caller: `orbit/torus.py:152`, through :926.*

**Concludes.** One output, a kernel, made once and kept. A run returns one sum. By the contract of `FusedKernel.run` (`arith/balls.py:634-674`) its rows enclose numbers whose sum is exactly

Σ_ν Σ_j w_ν·c_j·((Re z_νj)² + (Im z_νj)²).

With the assumption on the keys this is Σ_ν w_ν·(mean over the torus of f²) for f = Σ_j mult_j·Re(z_j e^{ij·a}), if z₀ is real; if z₀ is not real, it is larger. So it is an upper bound for w_ν ≥ 0. The argument of the function is not used; both calls pass 0.

**Computes.** The sum above in balls.

**Why.** The mean of (2Re(z e^{ij·a}))² is 2|z|², different keys are orthogonal, and mult_j = 2 for j ≠ 0. For j = 0 the mean of (Re z₀)² is at most |z₀|².

**In Lean** (`box.lean`, `parseval_program.contract`). The balls that line 290 computes at each node and key enclose ‖z_νj‖²·mult_j·w_ν; this needs nothing about rounding beyond the ball operations. The exact sum of these numbers is Σ_ν w_ν·G_ν, G_ν the mean over the torus of f², if the amplitude at key 0 is real, and is not below it if w ≥ 0. For weights that bound integrals from above the sum bounds ∫G; for signed weights with relative error E it is within E·∫G of ∫G, again if the amplitude at key 0 is real. That the partial sums of the kernel enclose this sum is the contract of `FusedKernel.run`, not repeated there.

**Used by.** `cell_tangent` (:420); `parseval_sums` (:1095), so `cell_norms` (:1119) and `cell_curl` (:1144). For `cell_curl` a lower bound is needed as well: there key 0 must have a real amplitude. *Data check `data/read.py:415`: `_half_families`, conclusion 4.*

**Open.** Nothing.

## `row_square` (lines 293-296)

**Assumes.**
- `rows` holds doubles; nothing is assumed about them.
- The sum over the last axis is made of n−1 rounded additions in some order. *Specification: PyTorch.*
- n·u is small. *Caller: n is a number of samples, at most 404² (:473, 524, 525, 788, with `defect/ranges.py:80`), a number of keys (:512), or at most the length of a row that `add_pairing` tests to be below 2·10⁸ (:800, 848, with :546).*

**Concludes.** One output s, one number for each row x = (x₁, …, x_n); the input is not changed.
1. s ≥ 0, or s is +∞ or not a number.
2. If one x_k is infinite or not a number, or the sum is too large, s is not finite.
3. If s is finite: |s − Σx_k²| ≤ ((1+u)ⁿ − 1)·Σx_k² + 1.01·n·2⁻¹⁰⁷⁵.

So √(Σx_k²) ≤ (1 + (n+1)u)·√s + √n·2⁻⁵³⁷. The callers use this last form; the second term is the price of squares below 2⁻¹⁰²².

**Computes.** The rounded squares and their rounded sum.

**Why.** Each square has relative error u, or absolute error 2⁻¹⁰⁷⁵ if it is very small. A sum of numbers ≥ 0 with at most n−1 roundings on each path loses at most the factor (1−u)ⁿ⁻¹; additions of very small numbers are exact. The root of a sum is at most the sum of the roots.

**Used by.** :473 (`cell_tangent`), :512 (`test_field_analysis`), :524, 525 (`analyse_samples`), :788, 800 (`cell_quadratic`), :848 (`cell_linear`).

**Open.** Nothing in the function. The callers must pay √n·2⁻⁵³⁷; see `cell_tangent`.

## `upper_end` (lines 302-305)

**Assumes.**
- (h, l, r) encloses a real number x (`Audit/Common/Words.md`, section 2), and l and r are present. *Caller: results of a kernel or of `evaluate`: :398 (weights), :740 (weights), :754, 755 (squares of curl and velocity), `orbit/suprema.py:239` (|∇W|² and its square times weights), `adjoint/second_model.py:143` (|z|² times weight). A missing l or r would raise an error.*
- The maximum with 0 (`clamp`) hands on "not a number". *Specification: `Assumptions.md`, section 8, L6; source of PyTorch 2.9.1.* The conclusion does not need it if a radius or a low word that is not finite comes with it.
- Sums and products on the card are rounded to nearest. *Specification.*

**Concludes.** One output v, entry by entry; the ball is not changed.
1. v ≥ max(x, 0), or v is not finite. Also for numbers below 2⁻¹⁰²².
2. If max(h,0) + |l| + r ≥ 2⁻¹⁰²², then v ≥ (1+4u)·max(x, 0). This is always so if the ball is a product made by a kernel, because its radius is at least 2⁻¹⁰⁰⁰ (`arith/kernels/balls.cuh:118-123`).
3. If l or r is infinite or not a number, v is not finite. If h = +∞, v is not finite. A ball with h = −∞ and finite l and r gives a finite v if |l| + r ≤ 2¹⁰²³; the sum |l| + r can overflow, and then v is not finite (l = r = 1.7·10³⁰⁸ gives v = +∞; an earlier text of this line said that v is always finite, which is false). A finite v of such a ball is right: the ball claims only x ≤ r, and v ≥ r.
4. v ≤ (1+12u)(max(h,0) + |l| + r) + 2⁻¹⁰⁷³.
5. v ≥ r, or v is not finite. So v ≥ 2⁻¹⁰⁰⁰ if the ball is a product made by a kernel. (`orbit/suprema.py:239` and `cell_tangent` use this.)

The callers take roots and sums of v; they use 1, 5 and v ≥ 0.

**Computes.** v = RN(RN(RN(max(h,0) + |l|) + r)·(1+8u)).

**Why.** x ≤ h+l+r ≤ max(h,0)+|l|+r =: s. Two additions lose at most (1−u)², the product at most (1−u), and (1−u)³(1+8u) ≥ 1+4u. If the sums are below 2⁻¹⁰²², they are exact, and rounding the product (1+8u)·s′ cannot fall below the double s′. For 5: the first sum is ≥ 0, so the second, rounded, is not below the double r, and the product is not below the second.

**Used by.** :398, 740, 754, 755; `orbit/suprema.py:239`; `adjoint/second_model.py:143`. The functions of the same name in `final.py` and `checks/clauses.py` are others.

**Open.** Nothing.

## `pairing_buffers` (lines 308-311)

Exact. It returns two new arrays of doubles on the card, all entries 0: one with the axes (row, component, node, 2 × keys) and one with the axes (row, component, node), for n rows, 3 components and m nodes. The number 2 × keys is read from the third output of `test_field_analysis`. Each call makes its own arrays, so nothing of an earlier piece of nodes is left in them. *That `zeros` gives 0 everywhere: PyTorch documents of `zeros` (2.9).* `analyse_samples` uses that the arrays share no memory with others, `pair_with_tests` that a component that nobody fills holds 0 in both. **Used by.** :450, 1063; :760 never runs, because its list of pairs is empty (`defect/defect.py:442`). **Open.** Nothing.

## `node_chunks` (lines 314-316)

Exact. For n nodes it returns the pairs (a, min(n, a+s)) for a = 0, s, 2s, … < n. The length s is a multiple of 128, at least 128. *Assumptions:* n ≥ 1 (*caller:* nt ≥ 1 by `CellGrid.at_cell`, page `orbit/cell_grid.md`, and N₂ ≥ 1); `per_node` > 0 (*callers* :364, where 1 is added, and :441, with at least one sample).

**What the callers use: each node 0, …, n−1 lies in exactly one piece a ≤ ν < e, and no piece is empty.** *Reason:* each piece ends where the next one begins, and the last one ends at n, since its a+s is ≥ n. The last piece can be shorter than 128. The quotient mem/`per_node` is rounded, but it decides only s; for every s ≥ 1 the statement holds. If mem is infinite or "not a number", the call stops.

**Used by.** `cell_tangent` (:365, :442). `cell_quadratic` and `cell_centre` cut the nodes in the same way with lines of their own (:717, :733-734; :1055, :1058-1059). **Open.** Nothing.

## `cell_tangent` (lines 319-490)

**Assumes.**
- `cplan` is the plan of this cell from `plan_tangent` for the same fields and forces, and the grid stands on this cell with at least the planned nodes, or with a slab of them. *Caller: `sweep`: :922 with the plan's nodes, :938 with 3 more nodes and 3 more samples in each direction with more than one sample. More nodes and samples keep conclusions 3-5 of `plan_tangent`.*
- `lam` encloses λ, rows for tangents; `dbeta` holds the exact dβᵢ. *Caller: `defect/defect.py:435, 437` and `defect/defect.py:396`.*
- `pairings` belongs to this pass and this part. *Caller: `defect/defect.py:419, 437-438, 470`; in the repeated computation `sweep` empties it and restores it (:931, 934, 943-944).*
- The balls of `slot_values`, i.e. of `evaluate_batch`, enclose the coefficients of all slots at the nodes, for each key, field and power of κ. *`slot_values`, conclusions 1 to 3.*
- `torus_samples` returns balls that enclose Σ_j mult_j·Re(z_j e^{ij·a_s}) at the sample points a_s, for each key once. *Contract of `torus_samples` (`orbit/torus.py:96-116`); keys by conclusion 3 of `plan_families`.*
- Weights W⁺ ≥ 0 and W° with the error E, as in the introduction. *`orbit/cell_grid.py:280-300`, tested there for their length (284-287) and for finite E ≥ 0 (298-299).*
- `node_symbols` encloses x, q̂ and R at the nodes, in the same order of nodes (first t, then x) as the weights and the amplitudes. *Contract of `node_symbols` above.*
- `forcing_mix`, `constant_ball`, `parseval_program`, `test_field_analysis`, `analyse_samples`, `pair_with_tests`, `add_pairing` (540-557) and `FusedKernel.run` (`arith/balls.py:634-674`) keep their contracts.
- For `add_pairing`: in a call in which one row is tiny (its section, Why, 3), the length and the error length of the other row are at most 10⁹⁸ for "tangent_tests" and 10¹⁰⁰ for "gram". *"tangent_tests": page `Common/Lengths.md`, section 5, a theorem (lengths at most 10⁹⁶ in a run that ended with PASS, `Common.Lengths.rows`; it uses L4 and L5, `Assumptions.md`, section 8). "gram": data check, `defect/ranges.py:151-158`, called at `defect/ranges.py:315`; it stands in a later stage, so this too is for a run that ended with PASS; see Why, The lengths in the Gram matrix.*
- The root on the card is rounded once. *Specification: `Assumptions.md`, section 5.* The quotient of an array by a number of Python is rounded at most twice. *Specification: section 8 there, L5; source of PyTorch 2.9.1.*
- No piece of the nodes is empty, and N₁N₂ < 2¹⁸. *`node_chunks` (:314-316); data check `defect/ranges.py:80` (|j| ≤ 100), so at most 404² samples (see `analyse_samples`). Used only for rounding.*

**Concludes.** Outputs: the returned list `terms`; new or larger entries of `pairings`; remembered tables of the grid; perhaps bits of the fault word. Everything below holds if no bit is set and the tested numbers are finite (`orbit/torus.py:145, 152`; :1187, 1189); otherwise the stage stops. If `sweep` cuts the cell into slabs of nodes, one call gives a part of the sums over nodes, and the statements about integrals hold for the sum over the slabs.
1. *Norms.* For each tangent i and each power (−1,…,−1, 0) with a ≥ 0 entries −1 that has an integrand, `terms` has entries with the name ("sq", (−1,…,−1, i)), one for each piece of the nodes. Each has a sum and a divisor. The sums enclose numbers, and the sum of these numbers over the divisor N₁N₂ is Σ_ν W⁺_ν·mean|A|² ≥ ∫|A|², with A = Fᵢ for a = 0 and A = Aᵢ⁽ᵃ⁾ else.
2. *κ on inner rings.* Entries ("sq", (−1, i)) with divisor 1, one for each group of keys and each of the slots 12-14. Together they enclose a number ≥ ∫|Aᵢ⁽¹⁾|².
3. *A missing name* means that the function is formally 0 on the cell for all tangents.
4. *Gram matrix.* Under ("gram", ring) the matrix (M_il, R_il) grows by a part of this cell: there are numbers g_il with |g_il − M_il| ≤ R_il (up to the loss of very small numbers in `add_pairing`, see there, Why) and ∫|Σqᵢ Fᵢ|² ≤ Σ_il qᵢq_l·g_il for **all** real q.
5. *Pairings.* If "z" is planned, "tangent_tests" [i][j] grows by a part (M, R) with |∫Fᵢ·ζⱼ − M| ≤ R + E·(∫|Fᵢ|²·∫|ζⱼ|²)^½ (up to the loss of very small numbers in `add_pairing`, see there, Why), and "weight_error" is at least E afterwards. If "z" is not planned on an inner ring, Fᵢ·ζⱼ = 0 there.
6. In the first round, while the grid collects its tables (`dry`), nothing is computed and "nothing" is returned (:333-337). `sweep` does not use that value (:906).

*Options.* `rows` is always empty (`defect/defect.py:438`), so :387 and :477-482 never act; nothing is claimed for them. `gram` is always true. `W0`, `mv` and `zs` are not used; `mem` only cuts the work into pieces. `bits` = 48 goes to the exact integer products behind `torus_samples`.

**Computes.** Exact objects: the upper sums and scalar products above. Steps:
- Centre: samples of all slots that the kernels need, and of A₀⁽¹⁾, at all nodes, kept in `held`. On an inner ring only slots with κ are needed from 12-14; they have only velocity keys (:357).
- Forces: Σ_l λ_il·b_l by `forcing_mix`, then samples.
- Tangents: in groups; samples of their slots. On inner rings the terms with κ go to `parseval_program`.
- For each tangent and power the kernel adds the balls of "weight × |A|²" over nodes and samples. For Fᵢ it also returns the balls (h, l, r) of its components F_ic at (ν, s).
- Gram: s_c = RN(RN√(RN(v/(N₁N₂)))·(1+8u)), where v = `upper_end` of W⁺ (c = 1) or of W⁺q̂ (c = 2, 3). The row f has the entries RN(h·s_c), and e² = Σ RN((|l| + r + 2u|h|)·s_c)² over nodes, samples and components. Then `add_pairing` of the rows f with themselves, all with the error length e.
- Tests: `analyse_samples` for each component, then `pair_with_tests`.

**Why.** *1.* The integrand is ≥ 0 with a valid tuple, and N ≥ 2M+1 makes the mean over the samples exact. *2.* Parseval, with W⁺q̂ for the slots 13, 14. *4.* s_c² ≥ W⁺_c/(N₁N₂): `upper_end` gains 4u, the factor 8u pays for division and root. Nothing is lost here for small numbers: the weights are products made by a kernel, so v ≥ 2⁻¹⁰⁰⁰, and N₁N₂ < 2¹⁸. Put g_il = Σ s_c²F_icF_lc. Then Σqᵢq_l g_il = Σ s_c²(ΣqᵢF_ic)² ≥ Σ W⁺·mean|ΣqᵢFᵢ|² ≥ ∫|ΣqᵢFᵢ|². And |RN(h·s_c) − F·s_c| ≤ (|l|+r+u|h|)·s_c + 2⁻¹⁰⁷⁵, so the row has at most the error (1+(n+9)u)·e + √n·2⁻⁵³⁶, n < 2·10⁸ its length (test :546). `add_pairing` pays the factor with 1+10⁻⁶. *5.* See `test_field_analysis`; at the samples ∫|F·ζ| ≤ (∫|F|²∫|ζ|²)^½, and both squares are averaged exactly.

*The lengths in the Gram matrix.* The squares of the length and of the error length of the row f are, up to a small factor, at most the enclosed sum of conclusion 1. Its root over all cells is `F_tangent`, and `defect/ranges.py:151-158` (called at `defect/ranges.py:315`) tests that it is ≤ 10¹⁰⁰. One entry gets one call for each slab of each cell of the ring. A ring has at most 99 cells (*data check* `defect/ranges.py:171`) and a cell has at most as many slabs as nodes in t, at most 144 in the certified run (*fact of the certified run*: the cut-off χ has degree 5, `orbit/fields/force_01/index.json`; the program's degree rules for this pass give the number of nodes). So there are at most 14,256 calls, and the number of calls times L is below 1.5·10¹⁰⁴. So the loss stays below 10⁻⁴⁹, and the radius has much more to spare (`add_pairing`, Why).

**Used by.** `defect/defect.py:437-438`, called by `sweep` at :906, 922, 938. The terms go to `add_sums` (:926, 940); the matrices through `export_pairings` and `join_parts` to `defect/defect.py:140-150` (4) and `defect/defect.py:229-232, 270` (5).

**Open.** Nothing.

## `test_field_analysis` (lines 493-516)

**Assumes.**
- `plan_z` is the plan of the test fields for this cell, `wz` the weights W°, `at_nodes` encloses q̂, and `torus_n` = (N₁, N₂) are the samples of the rows. *Caller: :388, 1053; :711 only if the list of pairs is not empty, and it is always empty (`defect/defect.py:442`).*
- The balls of `slot_values` enclose the amplitudes ζ_jc, c = 0, 1, 2. *`slot_values`, conclusions 1 to 3.*
- The keys are different and N > 2|j| in both directions. *Test :503-504; if it fails, there is no result.*
- `torus_matrix` returns balls that enclose e^{−ij·a_s} (factor 1 instead of mult_j), rows s, columns j. *Contract of `torus_matrix`, `orbit/torus.py:51-68`, conclusion 1.*
- The modulus of a complex array on the card has a relative error of at most 5u. *Specification: `Assumptions.md`, section 8, L1 (5u+4u²); source of PyTorch 2.9.1 with the CUDA table for `hypot`.* A relative error of 10⁻⁷ would be harmless, since `add_pairing` has the factor 1+10⁻⁶ and the matrix has a spare factor of 1.4 in `analyse_samples`.
- The maximum over an array hands on "not a number". *Specification: `Assumptions.md`, section 8, L6; source of PyTorch 2.9.1.*
- No group of keys is empty, and there are at most 40401 keys. *`cell_batches` leaves out an empty group (`orbit/defect_program.py:342-343`); data check `defect/ranges.py:80` (|j| ≤ 100), and each key once. Used only for rounding.*

**Concludes.** Three outputs, new arrays; no argument is changed. Let Z_jc(ν) = mult_j·W°_ν·(1 for c = 0, q̂_ν for c = 1, 2)·ζ_jc(ν), with the exact numbers W° that the balls enclose.
1. The first array holds real and imaginary parts of numbers Ẑ, with axes (test field, c, node, 2 × keys).
2. The second array e² has the axes (test field, c, node). If e² and the Ẑ of its row are finite: (Σ_j |Ẑ_jc − Z_jc|²)^½ ≤ (1+(K+9)u)·e + √K·2⁻⁵³⁶, K the number of keys.
3. The third array holds real and imaginary parts of a matrix D (samples × 2·keys). If **any** e² is finite, each finite complex entry of D is within 2.01u of e^{−ij·a_s}.
4. For a real F on the samples with the exact numbers A_j = (1/N₁N₂)·Σ_s F(a_s)e^{−ij·a_s}: the mean over the samples of F·ζ is Σ_j mult_j·(Re ζ_j·Re A_j + Im ζ_j·Im A_j). So Σ_ν W°_ν·mean(F·ζ) is the real scalar product of the vectors (A_jc(ν)) and (Z_jc(ν)).

If one column lies outside 2u, all e² become "not a number". Then the radius of the pairing is not a number and the test :1189 stops the stage.

**Computes.** Ẑ = the high word of the ball mult·W°·(q̂)·ζ, e² = Σ_j RN(|l|+r)² by `row_square`, group by group; D = the high words of `torus_matrix`; and max(|l| + r) < 2u over all entries of the matrix.

**Why.** |Ẑ−Z| ≤ |l|+r for each key; each key stands in one group. In 3, |D−e^{−ij·a}| ≤ |l|+r < 2u, up to the rounding of the tested number. In 4, ζ(a) = Σ mult_j·Re(ζ_j e^{ij·a}), and the mean of F·e^{ij·a} is the conjugate of A_j. The step from the mean over the samples to the mean over the torus is conclusion 1 of `widen_torus`.

**Used by.** `cell_tangent` (:388), `cell_centre` (:1053), `cell_quadratic` (:711, never in a certified run). The result goes to `analyse_samples` and `pair_with_tests`.

**Open.** Nothing.

## `analyse_samples` (lines 519-527)

**Assumes.**
- `zt` is the result of `test_field_analysis` for the same cell and the same samples. *Caller: :476, 1071; :767 never runs, because its list of pairs is empty (`defect/defect.py:442`).*
- `y` is a ball array (nodes × samples) that encloses the real numbers F(ν, a_s). *Caller: targets of a kernel at :464 and :1067.*
- `amp` (nodes × 2·keys) and `err2` (nodes) are arrays of their own. *Caller: `pairing_buffers`, :450, 1063.*
- At most 10⁶ samples. *Data check `defect/ranges.py:80`: |j| ≤ 100, so at most 401 samples in each direction, 404 in the repeated computation, together ≤ 163216.*
- The product `@` keeps the bound (P). *`arith/fma_products.py:126-128`.*
- Division by a whole number is rounded at most twice. *Specification: `Assumptions.md`, section 8, L5; source of PyTorch 2.9.1.*

**Concludes.** It returns nothing; `amp` and `err2` are overwritten in full. Let A_j(ν) be the exact mean over the samples of F(ν, ·)·e^{−ij·a_s}, and n = N₁N₂. If err2(ν) and all entries of amp(ν) are finite and D is good (conclusion 3 of `test_field_analysis`):

‖amp(ν) − A(ν)‖₂ ≤ (1+(n+9)u)·√err2(ν) + 2⁻⁵³⁵.

The norm is over real and imaginary parts of all keys. If an entry of y in row ν is infinite or not a number, or something overflows, then err2(ν) or an entry of amp(ν) is not finite; the pairing is then not finite and :1189 stops.

**Computes.** amp = RN((h·D)/n). With ρ = √(mean of (|l|+r)²), H = √(mean of h²) over the samples and K keys:

err2 = (ρ + H·√(2K)·(1.01n+4)u)², every step rounded.

**Why.** Four errors, for one node. (a) h instead of F: the harmonics are orthonormal over the samples (test :503), so by Bessel's inequality the coefficients change by at most ρ. (b) D instead of the exact harmonics: at most 2.01u·√K·H. (c) The product: by (P) at most 1.0001·n·u·√K·H, since cos²+sin² = 1 for each key. (d) The division: at most 2.01u·√K·H. (b)+(c)+(d) is at most √K·(1.0001n+4.1)u·H, a factor 1.4 below the allowance; this pays for the rounding of H and of the allowance. What remains is the rounding of ρ and of the last square. ∎

**Used by.** `cell_tangent` (:476), `cell_centre` (:1071), `cell_quadratic` (:767, never). `pair_with_tests` reads both arrays.

**Open.** Nothing.

## `pair_with_tests` (lines 530-537)

**Assumes.**
- `amp`, `err2` satisfy the conclusion of `analyse_samples` for the nodes a, …, e−1 and all rows and components; components that are exactly 0 have zeros in both. *Caller: :484 and :1078; the buffers start as zeros (:311), and components outside `e_slots` are formally 0. The call at :769 never runs.*
- `zt` is the result of `test_field_analysis` for the whole cell. *Caller, the same.*
- `rows` are the numbers of these rows in a table with `n_out` rows. *Caller: :484 a group of consecutive tangents, `n_out` their total number; :1078 one row.*
- `z_error` is the relative error E of the weights, finite and ≥ 0. *Caller: from `grid.weights`; test `orbit/cell_grid.py:298-299`.*
- `add_pairing` (540-557) keeps its contract: if rows a, c have distances at most ε_a, ε_c from exact rows, it adds the products to the middles, and to the radii enough to cover the error. *Contract of `add_pairing`; its first assumption allows the losses in ε_a and ε_c.*
- The lengths of the rows are at most 10⁹⁶, which `add_pairing` needs in a call with a tiny row. *Page `Common/Lengths.md`, section 5, `Common.Lengths.rows`, for a run that ended with PASS; it uses L4 and L5 (`Assumptions.md`, section 8).*

**Concludes.** It returns nothing. `pairings[key]` (made at the first call) grows, and so does the entry "weight_error". For each row i and test field j, the entry [i][j] of the table grows by a middle M and a radius R with

|Σ_{ν, a≤ν<e} W°_ν·mean over the samples of (Fᵢ·ζⱼ) − M| ≤ R, up to the loss in `add_pairing`, see there, Why, *Loss by small squares*.

"weight_error" becomes the larger of its old value and `z_error`; it is not inside R. Whoever reads R must add E·‖Fᵢ‖‖ζⱼ‖; `defect/defect.py:232` does.

**Computes.** Both arrays are written as rows with the same order (component, node, 2 × keys). The error length of a row is RN√ of the sum of its err2, of a test row RN√ of the sum of its e². Then `add_pairing`.

**Why.** Node by node and component by component the scalar product of the two rows is conclusion 4 of `test_field_analysis`. The factor q̂ of the components 1, 2 stands in Z, so the sum over c is Fᵢ·ζⱼ. Squares of errors on separate nodes and components add.

**Used by.** `cell_tangent` (:484, table "tangent_tests"), `cell_centre` (:1078, table "centre_tests"), `cell_quadratic` (:769, never). The tables are read at `defect/defect.py:229-232, 268-271`, the weight error is joined at :1182.

**Open.** Nothing.

## Words used from here on

The words at the head of the page hold. A number without a colon that follows a named file in the same item is a line of that file. In addition:

- **Fields.** dμ = R² dR dx. "Mean" is the mean over the two angles. For the components that the program stores, f·g = f₁g₁ + q̂(f₂g₂+f₃g₃).
- **Cells.** The class of a cell is 0 where the cut-off χ is 0 ("inner"), 1 where χ = 1, and 2 between. On cells of class 0 the number κ enters only the slots 12, 13, 14, at most to the first power (`orbit/defect_program.py:91-100, 153`); velocity and curl do not contain it there.
- **Weights.** For W° there is one function e with |e| ≤ E and Σ_n W°_n G(n) = ∫ G·(1+e) dμ for each G with the planned tuple. *Contract of `CellGrid.weights` (`orbit/cell_grid.py:280-300`), conclusions 1 and 2.* The rule is long enough by *test* `orbit/cell_grid.py:284-287`; E is finite and ≥ 0 by *test* `orbit/cell_grid.py:298-299`.
- **Dry run.** `sweep` calls each cell function twice. The first call only notes which tables are needed and returns nothing of use. All conclusions are about the second call.

## `add_pairing` (lines 540-557)

**Assumes.** For each row i of the first matrix there is an exact vector αᵢ in Rⁿ, and the program holds aᵢ and a number errᵢ. For each row j of the second there are γⱼ, cⱼ and err'ⱼ.
- |aᵢ−αᵢ| ≤ (1+2·10⁻⁸)·errᵢ + 10⁻¹⁵⁷ in Euclidean length, and the same for c. *Caller, all call sites:* :489 and :536 (rows from `analyse_samples`), :801 (`cell_quadratic`), :867 and :869 (`cell_linear`). There err is a rounded root of a rounded sum of at most 2·10⁸ squares. The sum and the root lose at most (n/2+3)u < 1.2·10⁻⁸; squares that are too small lose at most 10⁻¹⁵⁷.
- n < 2·10⁸, and both matrices hold doubles. *Test :546.*
- The matrix product on the card has in each entry an error of at most γₙ·|aᵢ||cⱼ| + 2nη, γₙ = nu/(1−nu). *Contract of `product`, the bound (P), `arith/fma_products.py:126-128`; see the head of the page.* A test in `require_float64_products` (:883) shows that small products are not set to 0.
- The library's Euclidean length has a relative error of at most 4·10⁻⁷; besides it may be too small by up to 10⁻¹⁵⁷, because squares below 2⁻¹⁰²² lose digits. (A purely relative bound would not be true for rows of very small numbers.) *Specification: `Assumptions.md`, section 8, L5; source of PyTorch 2.9.1 with a count by hand (at most (n/2+4)u < 1.2·10⁻⁸ and 2.3·10⁻¹⁵⁸).*
- If the key is already in the table, its two arrays have the shape (`n_out`, number of rows of c). `rows` names distinct rows, one for each aᵢ. *Caller:* each key is used at one call site, with fixed shapes in one pass; `rows` is a block of neighbouring rows for the tangents (:484, through :536) and "all" elsewhere.
- The final radius, summed over the 8 parts, is at least 10⁻³⁰(1−9u). *Data check: `defect/ranges.py:96-106`, called at 304-310, for all tables of the passes C, T, Q, L.*
- In a call in which one of the two rows is *tiny* (see Why), the length and the error length of the other row are at most 10⁹⁸. For the five tables with test fields: *page `Common/Lengths.md`, section 5*, which gives at most 10⁹⁶ from the tests of the data (`Common.Lengths.rows`), in a run that ended with PASS (one of the tests is a *later test*, `checks/side_conditions.py:632-637`). For the table "gram" 10¹⁰⁰ is enough, because an entry gets far fewer calls; this follows from a *data check*, `defect/ranges.py:151-158`, called at 315; see `cell_tangent`, Why, *The lengths in the Gram matrix*. In all other calls no limit is needed.

**Concludes.** One output: `pairings[key]`, two matrices M (middle) and P (radius). They are made with zeros if the key is new. The rows named in `rows` change, nothing else.
1. Let Σ be any matrix with |Σ−M| ≤ P before the call in those rows. After the call |Σᵢⱼ + αᵢ·γⱼ − M'ᵢⱼ| ≤ P'ᵢⱼ, if P' is finite. (Losses by very small numbers that a call does not pay itself are paid once, at the end, by the least radius 10⁻³⁰.)
2. If a, c, err or err' has an infinite entry or "not a number" in row i or j, then M'ᵢⱼ or P'ᵢⱼ is not finite. It stays so in all later calls, and the test :1189 stops the pass.

**Computes.** Exact object: the numbers αᵢ·γⱼ. Steps:
- mid = the held product aᵢ·cⱼ;
- rad = (err·(|c|+err') + |a|·(err' + 1.01·n·u·|c|))·(1+10⁻⁶) + 10⁻²⁹⁰, each operation rounded;
- M' = RN(M + mid);
- P' = RN(((P + rad) + 2u|M'|)·(1+8u)), each operation rounded.

**Why.** α·γ − a·c = (α−a)·γ + a·(γ−c). With |γ| ≤ |c|+|γ−c| the first line of the radius covers the data errors, and 1.01·nu ≥ γₙ since nu < 2.3·10⁻⁸; the terms 2nη are far below 10⁻²⁹⁰. The factor 1+10⁻⁶ pays the losses in err, in the lengths and in the roundings. The addition M+mid costs at most u|M'|. The factor 1+8u pays the roundings of the radius itself.
*What is left over.* The losses in err (2·10⁻⁸) and in the lengths (4·10⁻⁷) use at most 4.4·10⁻⁷ of the factor 1+10⁻⁶. (In the term with n·u two lengths are multiplied, but there 1.01 in place of 1 pays much more.) So at least 5.5·10⁻⁷ of each rad is unused, and half of each 2u|M'|. In all, at least about 5.5·10⁻⁷ of the final radius is unused. As this radius is at least 10⁻³⁰, **at least 5·10⁻³⁷ is to spare for the small numbers**, summed over all calls for one entry and all 8 parts.
*Loss by small squares.* Let δ = 10⁻¹⁵⁷. For one entry let A, C be the computed lengths and e, f the computed error lengths of the two rows. Each of them can be too small by δ, besides the relative losses above. Put x = e + 1.01nu·A, y = f + 1.01nu·C and R₀ = e(C+f) + A·y; rad is (1+10⁻⁶)·R₀ + 10⁻²⁹⁰, rounded.
1. The true error is at most |α−a|·(|c|+|γ−c|) + |a|·(|γ−c| + γₙ|c|) + 2nη. Put in |a| ≤ (1+4.1·10⁻⁷)A + δ, |α−a| ≤ (1+2·10⁻⁸)e + δ, and the same for c, f. The terms without δ are at most (1+4.4·10⁻⁷)·R₀. The terms with δ are at most 1.01δ·((A+2e) + (C+2f)) + 3.1δ². The numbers 3.1δ² and 2nη are far below 10⁻²⁹⁰. *Products that are themselves very small:* each product loses at most η/2 besides its relative error. In most places this is paid by 10⁻²⁹⁰. Only the loss in 1.01nu·C is multiplied again, by A; it is at most A·η/2. If y ≥ 2·10⁻¹⁴⁹, this is below 10⁻¹⁷⁴·R₀. If the second row is tiny (see 3), it is below 3·10⁻³²⁴·A and is contained in the bound of 4, which needs only 3.03·10⁻¹⁵⁷·L for the rest.
2. R₀ ≥ (A+e)·y, because y ≤ C+f. Also R₀ = C·x + f(A+e) ≥ (C+f)·x, because x ≤ A+e. So A+2e ≤ 2R₀/y and C+2f ≤ 2R₀/x.
3. Call the first row *tiny* if x < 2·10⁻¹⁴⁹, the second if y < 2·10⁻¹⁴⁹. If neither is tiny, the terms with δ are at most 2.02δ·(1/x+1/y)·R₀ ≤ 2.1·10⁻⁸·R₀. The unused part of rad pays this in the same call (4.4·10⁻⁷ + 2.1·10⁻⁸ < 10⁻⁶ − 10u), **however long the rows are.** More than 5.2·10⁻⁷ of rad is still unused then, so the 5·10⁻³⁷ above stay to spare.
4. If only the first row is tiny, A+2e is paid in the same way. What remains is 1.01δ·(C+2f) ≤ 3.1·10⁻¹⁵⁷·L, L the larger of C and f; the same with the rows exchanged. If both are tiny, A and C are below 2·10⁻¹³³, and at most 5·10⁻²⁹⁰ remains.
5. If all numbers of a row are exactly 0, high words, low words and radii, then a = α = 0 and nothing is lost.

*Number of calls.* In the five tables with test fields one entry gets fewer than 2·10¹¹ calls. Each call for an entry treats at least one node of a cell of class 0, because only there the plans have the tuple for the tests (:265, 658, 812, 1009). So it is enough to count nodes.
- *Nodes of such a cell: at most 144·128.* For a tuple put Ψ = n_t+p_t+p_s−2p_d. In a product Ψ is added, in a join the larger one is taken. R, K, K1, K2, Z0 have Ψ = 0 (table at `slot_degrees`, page `orbit/defect_program.md`), and on class 0 there is no χ. A jet has Ψ ≤ 48+3+4+4 = 59 (*data check* `defect/ranges.py:45-93`: degree ≤ 48, exponents ≤ 4). So a slot has Ψ ≤ 59, and |F|², with at most four slots in a product, has Ψ ≤ 236, p_d ≤ 12, p_t ≥ −4, p_s ≥ −4. By `weight_rule` (`orbit/cell_grid.py:256-278`) the rule needs at most Ψ+2p_d+8+nw ≤ 284 in t, with nw ≤ 16; the last ring, where nw is doubled, has class 1. In x a slot needs at most 56, all together at most 4·56+2+8+16 = 250. The rounding :201 gives 144 and 128.
- *Cells: at most 100,344·99.* The breaks in t are those of the common mesh (at most 300, *data check* `defect/ranges.py:172`; it contains those of the fields, *test* `defect/defect.py:412-413`), the knots of χ, and at most 45 more (`refine_breaks`, conclusion 3, ratio 1.5). The grid of the stage `norms` contains the knots of the same χ and has at most 10⁵ cells (*data check* `defect/ranges.py:240`). So there are at most 299+10⁵+45 rings. In x there are at most 99 cells (`defect/ranges.py:172`).

The product is below 1.84·10¹¹. (An old count gave 8·10¹¹; other pages still use this larger number.) So with L = 10⁹⁸ in the calls with a tiny row the whole loss is below 6·10⁻⁴⁸. Even with L = 10¹⁰⁶ it is below 6·10⁻⁴⁰, about a thousandth of what is to spare.

*The lengths in the five tables with test fields* (`LIMITS.md`, section 5) are bounded by `Common.Lengths.rows`; that the program's rows are rows of that statement is by hand. A length can come out too small by about 10⁻¹⁵⁷, because small squares become 0; the loss in the radius is this number times the other length. By Why, 3 to 5, this matters only in a call in which one row is tiny and not exactly 0. Then the length and the error length of the *other* row need a limit, and 10⁹⁸ is enough. No line tests these lengths, and no line excludes tiny rows. But the tests of the field data, of the grid and of the size of a row bound them: in a run that ended with PASS every length and every error length is at most 10⁹⁶ (page `Common/Lengths.md`). The three sizes that an older estimate took without a test (at most 100 scalars with the same key and name; (1+e_t)(1+e_x) ≤ 1001; error lengths ≤ 10⁹⁸) are not assumed there: the first is replaced by the CUDA limit for the arguments of a kernel or by the memory of the card, the second by the interpolation theorem that the program uses, the third is derived.

**In Lean** (`box.lean`, `add_pairing.contract` and `add_pairing.loss`). The statement proved for one call is sharper than conclusion 1 and keeps the account of *What is left over* in it. If the new radius is finite, then the old entry, the new middle, both error lengths and both rows are finite, and there is a number loss ≤ 7·10⁻¹⁵⁷·L, equal to 0 if neither row is tiny, such that for all S and lam:
if |S−M| ≤ (1−3·10⁻⁷)·P + lam, then |S + α·γ − M'| ≤ (1−3·10⁻⁷)·P' + lam + loss.
With lam = 3·10⁻⁷·P, and as P ≤ P' (also proved), this gives conclusion 1 up to the loss: if |S−M| ≤ P, then |S + α·γ − M'| ≤ P' + loss; the theorem states this too. So at least 3u of each radius stays unused. Differences from the text above:
- *Tiny* in Lean: error length below 2·10⁻¹⁴⁹ and Euclidean length of the row below 10⁻¹³². This contains the tiny rows of Why, 3, and it can be said without the computed lengths. L ≥ 1 bounds the length and the error length of the *other* row.
- Also assumed: err and err' are +∞, not a number, or ≥ 0 (each is a rounded root of a sum of squares, first assumption); the radius before the call is so, too (zero for a new key, else the radius that an earlier call left, for which the theorem shows it); `rows` names distinct rows (fifth assumption; the program does not test it); and the library length is not too large either: at most (1+4·10⁻⁷) times the true length plus 10⁻¹⁵⁷ (`Assumptions.md`, section 8, L5, for rows of fewer than 2·10⁸ entries); a finite library length means a finite row (L5: the squares are added as doubles); and the two conditions of `product.contract` on the fault word hold.
- `add_pairing.loss`: for one entry, with the number of calls times L at most 2·10¹⁰⁹, the exact sums over the parts satisfy |Σ α·γ − Σ M| ≤ (1−3u)·Σ P + 10⁻⁴⁶. (`join_parts` adds the tables of the parts as exact fractions.) For the table "gram" (at most 14,256 calls in the certified run, L = 10¹⁰⁰; section `cell_tangent`, Why) this is the second case of `Sound.gram` in `defect/defect.lean`; the other half of that case is the data check on the summed radius. For the five tables with test fields there are fewer than 2·10¹¹ calls, with L = 10⁹⁸. The count of calls and the bound L are hypotheses of the theorem, from the text of this page and `Common/Lengths.md`; that the radii are finite at the end is the test :1189.
- The least radius 10⁻³⁰ is not used by these two theorems.

**Used by.** `cell_tangent` (:489), `pair_with_tests` (:536), `cell_quadratic` (:801), `cell_linear` (:867, :869).

**Open.** Nothing.

## `quadratic_program` (lines 560-613)

This function works with formal expressions only. For two fields 0 and 1 let v_s be the velocity and o_s the slots 3 to 5, so the curl is ω_s = o_s/R. It returns, and keeps for later calls with the same set of slots:
- `curl_sq` = R⁻²(o₀²+q̂(o₁²+o₂²)) = |ω|² and `vel_sq` = |v|² for one field, and a kernel that encloses both;
- `fields`: the components of ω₀×v₀, and those of ω₀×v₁ + ω₁×v₀. In the stored components ω×v is R⁻¹(q̂(o₁v₂−o₂v₁), o₂v₀−o₀v₂, o₀v₁−o₁v₀);
- `integrands`: the square |ω₀×v₁ + ω₁×v₀|²;
- two kernels for the squares of `fields`. They never run: `defect/defect.py:442` gives an empty list of pairs;
- `degree_cache`, an empty table that `plan_quadratic` fills.

**In Lean.** `cell_quadratic.sq_kernel_any_order` (`Audit/Common/BoxQuadraticOrder.lean`): if the balls of the slots, of q̂ and of R enclose their numbers, the balls of the kernel of |ω|² and |v|² enclose these two numbers, over the slots that are present (the others are 0) and with the operands of each addition and multiplication in either order. Nothing else of this function is in Lean.

*Assumptions.* The argument is the table of slots of `plan_families` with kind "R" (*caller* :636, the only one). A slot that is not in the table is formally 0, which is right because no field has this component on the cell. *Test* :598: none of the expressions is formally 0. The formulas belong to the frame of the slots, in which two of the three directions carry the factor √q̂ (*`DefectFormulas.slots`, `orbit/defect_program.py:156-215`, for the meaning of the slots*). The kernel encloses its expressions if the balls put in are valid (*caller*: `FusedKernel`, `arith/balls.py:510-674`).

*What the callers use.* `plan_quadratic` uses the expressions for degrees. `cell_quadratic` uses the kernel of |ω|² and |v|², together with |ω×v| ≤ |ω||v|. So an error in `fields` could only change a planned degree. **Open.** Nothing.

## `cross_program` (lines 617-627)

It returns one kernel, made once, for the three numbers q̂·R⁻¹·w·(v×ζ)_c, c = 1, 2, 3. Here (v×ζ)₁ = v₂ζ₃−v₃ζ₂ and so on cyclically, in the stored components of two vectors v and ζ, and w is a weight.

**In Lean.** `cell_quadratic.cross_kernel_any_order` (`Audit/Common/BoxQuadraticOrder.lean`): if the balls of v, ζ, q̂, R and w enclose their numbers, the balls of this kernel enclose the three numbers, with the operands of each addition and multiplication in either order.

*Why the factor q̂.* In the frame each of the directions 2 and 3 carries √q̂. Each term of the triple product ω·(v×ζ) contains both, so the whole product is q̂·Σ_c ω_c(v×ζ)_c. With o = Rω this gives Σ_c o_c·(q̂ R⁻¹ w (v×ζ)_c) = w·ω·(v×ζ) = w·(ω×v)·ζ.

*Assumptions.* The balls for v, ζ, q̂, R and w are valid (*caller* :783-799, the only one). The kernel is right for valid balls (`arith/balls.py:510-674`). *What the caller uses:* the enclosure of the three numbers and the identity above. **Open.** Nothing.

## `plan_quadratic` (lines 630-676)

It fixes, for one cell, the nodes and the samples in the angles for the pass Q. The k fields U_i are the tangents, ζ_j the adjoint fields. It computes with whole numbers and formal expressions only.

*Assumptions.* `plan_families` gives each slot that is present, with a valid degree tuple and the largest |k₁|, |k₂| of the velocity keys (J); `count_degree` and `join_degrees` give valid tuples for expressions (*contracts of these functions, `orbit/polynomials.py:88-137`*). The rows `z3` are among the fields `zs`. *Caller: `defect/defect.py:440-441`, the only one.* There `zs` is empty if no rows `z3` are wanted.

*Result.*
1. Nothing is returned if no tangent has a slot on the cell. Then all U_i are 0 there. For the pass Q this would stop the run, because every cell must have a plan (*test* `defect/defect.py:381`).
2. The tuple "ow" is valid for |ω_i|²|U_l|² for all i, l and each fixed κ. The tuple "fields" belongs to an integrand that is not computed in this run; it can only make the rule longer.
3. If the cell has class 0, `zs` is not empty and some ζ_j has a slot there, the tuple "z" is valid for each term of (ω_i×U_l)·ζ_j; it has two more degrees in x for the factor q̂. Otherwise there is no "z", and the pairings with ζ are 0 on this cell or are not wanted (class ≠ 0, or no rows).
4. Nodes: N ≥ ⌊d/2⌋+1 in each direction, for the largest degree d that is needed. *Test* later, `orbit/cell_grid.py:284-287`.
5. Samples: at least 4J+1 in each angle. |ω_i|²|U_l|² is a trigonometric polynomial of degree at most 4J, so its mean over the samples is exact. With "z" the number is also at least 2J+z+1 and 2z+1, where z is the largest index of the keys of the ζ_j. This is *tested* again at :727.
6. `cost` and `row_bytes` only share out work and memory.

*What the caller uses:* items 2 to 5, in `cell_quadratic`. **Open.** Nothing here. *Remark:* see `cell_quadratic` on the retest.

## `cell_quadratic` (lines 679-805)

**Assumes.**
- The plan is that of `plan_quadratic` for this cell. *Caller: `sweep` (:906, :922, :938) with `defect/defect.py:440-442`.*
- `slot_values` with `select_field` gives, for each field, slot and key, a ball that encloses the amplitude at each node, for each κ with |κ| ≤ the bound of the grid. `torus_samples` turns them into balls for the values at the samples, if no fault is reported. *Contracts of `slot_values` and of `torus_samples` (`orbit/torus.py:96-116`). The fault word is read at `orbit/torus.py:145` and :1187.*
- `upper_end` gives a double ≥ (1+4u)·max(z,0) for each z in the ball (for very small numbers at least max(z,0)). *Caller: :302-305.*
- The weights are those of "Words used from here on". The balls of the nodes are valid.
- |U_l| ≤ 10¹⁰ on the cell. *Data check: `defect/ranges.py:109-111`, called at 313. It stands in a later stage and tests the bound of the pass S.* It is used only for very small numbers.
- The matrix product satisfies (P), see `add_pairing`; a sum of products ≥ 0 is ≥ 0 or not finite.
- Division of an array by the whole number ns (:756) is rounded at most twice. *Specification: `Assumptions.md`, section 8, L5; source of PyTorch 2.9.1.*
- The kernels of `sq_kernel` and `cross_program` enclose their expressions, and the ball of W°/ns (:782) encloses W°/ns. *Contracts of `FusedKernel` and of the operations of `arith/balls.py`.*
- All six slots 0 to 5 of the tangents, and slots 0 to 2 of the ζ_j, are in the plan if item 3 below is wanted. A missing one raises an error (:723, 786, 795-797), so there is no result.
- The list `pairs` is empty. *Caller: `defect/defect.py:442`.*

**Concludes.** Outputs: a pair (list, matrix B of size k×k), two entries of `pairings`, and tables kept by the grid.
1. The list is empty. The branches for pairs (:710-711, :760-770) do not run.
2. Let n run over the nodes of the slab, N_n their number, C ≤ 5·10⁷ the number of samples in one block (*test* :718). For all i, l and each fixed κ

   B_il ≥ (1−(C+c+4)u)·Σ_n W⁺_n · mean of |ω_i|²|U_l|² − 10²⁰·2⁻¹⁰⁷³·N_n,

   with c the number of blocks. Added over the slabs of a cell, the sum on the right is ≥ ∫|ω_i|²|U_l|² dμ over the cell, by the meaning of W⁺. All entries are ≥ 0, or not finite. An entry that is not finite stays so and stops the run at :1179.
3. On a cell with plan "z", for the rows ζ_j of `z3` (n_z of them): the numbers Σ_n W°_n·mean((ω_i×U_l)·ζ_j) are added to entry (i, l·n_z+j) of "second_order_tests", in the sense of conclusion 1 of `add_pairing`. If no ζ_j has a slot on the cell, nothing is added, and the exact number is 0.
4. "weight_error" becomes the larger of its old value and E, if item 3 adds something.

*What the callers make of it.* `sweep`, `join_parts` and `defect/defect.py:105` add the matrices over the slabs, cells, parts and rings. The count stands on the page `defect/defect.md`, `_sweep_part` (Why, *Item 2*): with at most 10⁵ nodes in a cell and 99 cells in a ring, fewer than 6.981·10⁷ roundings act on an entry of one ring in one part, those of item 2 above included, and the lost small numbers are below 10⁻²⁹⁵. The sum over the parts and over fewer than 4·10⁵ rings adds less than 4.1·10⁵ (`_quadratic_factory` there). Together this is below 7.1·10⁷u < 7.9·10⁻⁹. The factor 1+10⁻⁸ and the summand 10⁻²⁸⁰ at `defect/defect.py:106` pay all. So 4πP_il bounds 4π∫|ω_i|²|U_l|² dμ over a zone, for each fixed κ, hence the square of the norm of ω_i×U_l. For item 3 the caller adds "weight_error" times the norms (`defect/defect.py:242-259`) and reads the columns in the same order.

**Computes.**
- For each sample: T_i = RN(up(|ω_i|²)·up(W⁺)), V_l = up(|U_l|²), up = `upper_end`. B = Σ over blocks of RN(T·Vᵀ/ns), ns the number of samples.
- For item 3: a = the high words of R·ω_i at all samples, error = root of Σ(|low|+rad)². c = the high words of q̂·R⁻¹·(W°/ns)·(U_l×ζ_j) from `cross_program`, error in the same way. The number 1/ns enters as an exact fraction (:782), so the ball of the weight pays its rounding. Then `add_pairing`. The samples are enough for the products by *test* :727.

**Why.** *Matrix.* Each factor is an upper bound and 4u in it pays the rounding of T. All summands are ≥ 0. So only the chain of at most C additions, the division and c additions lose, each step at most the factor 1−u. If the numbers are so small that `upper_end` gains nothing, the rounding of T loses one more. A product T that is too small loses at most 2⁻¹⁰⁷⁵, times |U_l|² ≤ 10²⁰. *Pairing.* (ω×U)·ζ = ω·(U×ζ); the sum over nodes, samples and components is a scalar product of two long vectors. The small numbers of `add_pairing` concern item 3; see there, Why.

**In Lean.** Two steps are in `box.lean` (`cell_quadratic.contract`). The step to the integral and conclusion 3 are in `Audit/Common/BoxQuadratic.lean`.
- Conclusion 2 (lines 740, 754-756): the inequality for one slab, and that each entry is ≥ 0, +∞ or not a number; not the stop at :1179. Hypotheses: each block has a node and at most C ≤ 5·10⁷ samples (*test* :718); there are at most 10⁹ blocks (*memory*: all blocks but the last have at least 128 nodes (:717), and the weights of the nodes of a slab are on the card, at least 8 bytes for each node; a card of less than 10¹² bytes holds at most 1.25·10¹¹ nodes); `upper_end` of each ball is ≥ 0, +∞ or not a number (*`upper_end.contract` in `box.lean`, first part, for a ball that encloses a number*); the balls enclose numbers W⁺ ≥ 0, |ω_i|² ≥ 0 and 0 ≤ |U_l|² ≤ 10²⁰; and the two conditions of `product.contract` on the fault word hold.
- The error lengths of the rows (lines 785-788 and 799-802): if err and the high words h are finite, |h−F| ≤ (1+2·10⁻⁸)·err + 10⁻¹⁵⁷, F exact numbers in the balls, for a row of at most 2·10⁸ entries (*test* :546; a longer row gives no result). This is what `add_pairing.contract` asks; where its new radius is finite, it gives that the rows, so h, are finite.
- Conclusion 2, the step to the integral: `cell_quadratic.integral`. It takes the exact sum over the slabs; the rounded additions of the callers are counted on the page `defect/defect.md`.
- Conclusion 3: `cell_quadratic.second_order`, for one block, with the call of `add_pairing`. The identity (ω×U)·ζ = ω·(U×ζ) is `cell_quadratic.triple`. The long rows are `long_rows`, and `number_mean` gives the mean over the two angles.

Not in Lean, since nothing is rounded there: conclusions 1 and 4 (a branch that does not run, and the larger of two doubles), and which slot goes into which row.

**Used by.** The pass Q through `sweep` (`defect/defect.py:442`).

**Open.** Nothing.

*Remark:* the retest in `sweep` compares sums and pairings, but not B. For the pass Q the sums are empty, and on cells of class ≠ 0 there are no pairings either. The count of retested cells asked for at `defect/defect.py:119` therefore says nothing about B. The tuple "ow" and the 4J+1 samples rest on `plan_quadratic` alone.

## `plan_linear` (lines 808-830)

It plans the pass L for one cell. A are the tangents and the forces b_l, `zs` the adjoint fields ζ_j. It returns no plan (`None`, or an empty table, which counts as none) if the class is not 0, if no field has a slot, or if no ζ_j has one. In the last case all pairings on the cell are 0. *Test* `defect/defect.py:375`, 381: in this pass every inner cell must have a plan, else the run stops.

Otherwise it returns the slots of all fields together and one degree tuple: the join over all slots of A and ζ, plus the join over the slots of ζ, plus two degrees in x for q̂. This tuple is valid for each product A_c ζ_c and q̂A_cζ_c of amplitudes. The κ-rows of `cell_linear` are the same amplitudes times constants, so it is valid for them, too. The nodes satisfy N ≥ ⌊d/2⌋+1; *test* later at `orbit/cell_grid.py:284-287`. No angles are sampled.

*Assumptions.* The tuples of `plan_families` are valid; `join_degrees` gives a tuple valid for both arguments (*caller*: `orbit/box.py:59-77`, `orbit/polynomials.py:88-106`). *Used by* `defect/defect.py:444`. **Open.** Nothing.

## `cell_linear` (lines 833-871)

**Assumes.**
- The plan is that of `plan_linear`, for the fields in the order: k tangents, the forces, the adjoint fields. The arguments are nA = k + number of forces and nT = k. *Caller: `defect/defect.py:444-445`.*
- `slot_values` gives balls that enclose the amplitudes; a field without a slot gets 0. *Contract of `slot_values`.*
- All keys of all fields lie in the half k₁+k₂ > 0, or k₁+k₂ = 0 and k₁ ≥ 0. So the keys of all fields together never contain both k and −k for k ≠ 0. The stored coefficients at key 0 are real; there k₁−k₂ = 0 and k₁+k₂ = 0, so every term with i is 0 and the amplitudes are real. *Data checks: `_half_families` (`data/read.py:368-441`), conclusions 1, 2 and 4.* Each key stands in one group. *`plan_families`, conclusion 3.*
- The table "w" of the grid holds k₁−k₂ exactly. *Conclusion 3 of `number_keys`; `orbit/defect_program.py:280`.*
- The balls of W° and of q̂ enclose the numbers at the same nodes in the same order as the amplitudes. *`CellGrid.weights`, `node_symbols`, `slot_values`, conclusion 1.* What `evaluate` returns encloses the exact products. *Contract of `Ball.evaluate`, `arith/balls.py`.*
- The modulus of a complex array has a small relative error; 10⁻⁹ would do. *Specification: `Assumptions.md`, section 8, L1, which gives 5u+4u² and a loss of at most 2.5η; source of PyTorch 2.9.1 with the CUDA table for `hypot`.*
- The root on the card is rounded once. *Specification: `Assumptions.md`, section 5.*
- For the rest: the assumptions of `add_pairing`. The lengths are bounded on the page `Common/Lengths.md`.

**Concludes.** The returned list is empty. The outputs are three entries of `pairings`; in the sense of conclusion 1 of `add_pairing`:
1. "linear_tests" (nA rows): Σ_n W°_n·mean(A_i·ζ_j) is added to entry (i, j).
2. "kappa_tests" (k rows; k > 0, because a cell with a plan has a ζ_j and there are k of them, `defect/defect.py:353`): the same with A_i replaced by the field A_i* whose amplitudes are −(i/2)(k₁−k₂) times those of A_i. On inner cells this is the coefficient of κ in the equation for the tangent, as the caller uses it (`defect/defect.py:234-237`). There it is multiplied by dβ.
3. "weight_error" becomes the larger of its old value and E.

**Computes.** By Parseval mean(A·ζ) = Σ_k mult(k)·Σ_c g_c·Re(A_{c,k}·conj ζ_{c,k}) with g = (1, q̂, q̂). So the pairing is one scalar product of two real vectors with an entry for each slot, node, key and for real and imaginary part. First vector: high words of A, or of A times −(i/2)(k₁−k₂). Second: high words of the ball product ζ·mult·W°·g. Error of a row: rounded root of the rounded sum of (|low|+rad)², where |low| is the modulus of the complex low word. Then `add_pairing`.

**Why.** Let W° be the exact weights and γ, α the exact vectors that belong to the rows.
1. *Same places.* The three lists are filled in one loop over slots and pieces, and each array is laid out by the same change of shape: field first, then node, key, real and imaginary part. So equal places of all rows belong to the same slot, node and key. Row i of the first matrix has the exact entries Re and Im of A_{c,k}(ν). Row j of the second has Re and Im of mult_k·W°_ν·g_c·ζ_{c,k}(ν), with q̂ in g for the slots 1 and 2 (:860). The rows of :864 have those of −(i/2)(k₁−k₂)·A_{c,k}(ν). The numbers mult_k and k₁−k₂ are exact doubles, −i/2 is an exact factor, and all products are made by `evaluate`; so the balls enclose these entries. The places c₀ are places in `vel_keys` (`slot_values`, 2; the plan has only velocity slots). A slot or key without a piece has amplitude 0 for all fields (`slot_values`, 3) and adds nothing to the exact sum.
2. *Parseval.* For numbers X, Y: Re X·Re Y = ½Re(XY + X·conj Y). Put X = x·e^{ik·a}, Y = y·e^{il·a}, with k, l keys of the set. The mean of e^{i(k−l)·a} is 0 for k ≠ l; that of e^{i(k+l)·a} is 0 unless k = l = 0, by the assumption on the keys. So the mean of mult_k Re X·mult_l Re Y is 0 for k ≠ l, and ½·4·Re(x·conj y) = mult_k·Re(x·conj y) for k = l ≠ 0. For k = l = 0 it is xy = Re(x·conj y), as x, y are real; for A* the factor k₁−k₂ is 0 there. The sum over the slots with g gives the formula under Computes. As Re(x·conj y) = Re x·Re y + Im x·Im y, αᵢ·γⱼ = Σ_ν W°_ν·mean(A_i·ζ_j)(ν), and the same for A_i*.
3. *Error length of a row.* Let N be the number of complex entries of a row, so n = 2N < 2·10⁸ (test :546, before anything is stored). If h and r of an entry are finite, |z−h| ≤ |l|+r, as r bounds the modulus of z−h−l. With m the computed modulus of l: |l| ≤ (1+5.01u)m + 3η. With s = RN(m+r): |l|+r ≤ (1+6.1u)s + 4η. Let S be the result of `row_square` for the numbers s. Then √(Σs²) ≤ (1+(N+1)u)√S + √N·2⁻⁵³⁷, and √S ≤ (1+1.01u)·err. Together

   |a−α| ≤ (1+(N+9)u)·err + 1.01√N·2⁻⁵³⁷ + 4η√N ≤ (1+1.2·10⁻⁸)·err + 3·10⁻¹⁵⁸.

   This is the first assumption of `add_pairing`. (With a relative error 10⁻⁹ of the modulus the factor is 1+1.3·10⁻⁸, still enough.)
4. *Not finite.* If r is infinite or not a number, so are s, S or err. If a part of h is, the entry stands in the row itself. Both cases are conclusion 2 of `add_pairing`; test :1189 stops the pass.
5. *Conclusions 1 and 2* are conclusion 1 of `add_pairing` with all rows, `n_out` = nA and k. *Conclusion 3:* the maximum of two finite numbers ≥ 0 (test `orbit/cell_grid.py:298-299`). In the dry run the empty list is returned before anything is stored.
6. *A\* is the coefficient of κ.* On class 0, χ and its derivatives are 0. κ stands only in the factor i(k₁−k₂)(Z₀+κ) of the time derivative (`orbit/defect_program.py:91-107`), with the factor −½. So the coefficient of κ in the slots 12, 13, 14 is −(i/2)(k₁−k₂) times the slots 0, 1, 2 of the same field (`orbit/defect_program.py:139-154, 205-212`). The curl of the curl, the pressure and velocity times curl contain no κ there. ∎

**Used by.** The pass L through `sweep`; the results at `defect/defect.py:236`, 272.

**Open.** Nothing.

## `sweep` (lines 874-958)

**Assumes.**
- `plan_of_cell` returns nothing only if the cell contributes 0 to every sum of the pass, or if the caller does not need the cell. Otherwise it returns a plan with a positive cost. *Caller:* the plan functions of this file, `orbit/suprema.py:49`, 150 and `adjoint/second_model.py:171`. Where a cell is needed, `covered` tests it (`defect/defect.py:367-384`). `adjoint/second_model.py:170`, 210 gives no such test; there a cell without plan has δ = 0.
- `run_cell` works on the slab at which the grid stands, and what it returns or accumulates for slabs of one cell adds up to the cell. *Caller:* the cell functions; each forms sums over nodes, and the suprema take a maximum or a sum over nodes.
- `add_sums` replaces [M, P] by a pair that encloses the old sum plus the new partial sums divided by their divisor. It stops if a fault is reported, if a number is not finite, or if the exact test of the radius fails. *Contract of `add_sums`, `orbit/torus.py:140-169`.*
- `deal_cells` gives each group exactly one number 0, …, n−1 and depends only on its arguments. *Caller: `orbit/torus.py:237-245`.* So all parts of a pass share the cells in the same way. That the parts saw the same grid is a *test*: :1154-1159 and `defect/defect.py:526`.
- `pairings` is given whenever `chk` > 0. *Caller: `defect/defect.py:469-470`; the other two calls have `chk` = 0.* It is the dictionary into which `run_cell` writes (`defect/defect.py:432-451`). With `chk` > 0 `run_cell` leaves its results only there and in what it returns, and it does not change the plan. *Caller: the passes C, D, T, Q, L, N, by reading; the passes H, S, F, which collect elsewhere, have `chk` = 0 (`defect/defect.py:44, 469`).*
- `run_cell` returns a list of (key, partial sums, divisor), or a pair of such a list and a matrix with entries ≥ 0 (pass Q). *Caller: the cell functions.* `row_bytes` and `slab_memory` are > 0. *Caller: a plan has at least one key and one field (`bytes_per_node`); with 0 the division :920 would stop the run.*
- `kappa_bound` is at least the exact bound of |κ|. *Caller: `defect/defect.py:399-402` rounds it up; elsewhere κ does not occur.*
- `CellGrid.__init__` and `number_keys` keep their contracts (page `orbit/cell_grid.md`). All fields of the call have the constants `par`, and the fields whose equation contains χ have the cut-off `chi`. *Test `defect/defect.py:354-357`; `adjoint/second_model.py:53`, where no cut-off is given.* The keys are numbered once for each grid (:884-886).
- `part` = (p, n) with whole numbers 0 ≤ p < n. *Caller: `defect/defect.py:390` (n = 8); `adjoint/second_model.py:173`, 214 ((0, 1)).*

**Concludes.** Outputs: a dictionary; changes in `pairings`; whatever `run_cell` accumulates; the grid and its tables, which are dropped. Besides, the fields get their places in the list of keys (`number_keys`) and may keep coefficients on the card, `PROGRAMS` gets new entries, and the helper processes for the tables are running (:882).
1. `cells`: the cells of this part, also those without a plan. For a fixed number of parts each cell of the grid is in exactly one part. `n_cells`: the number of all cells of the grid, equal to rings times intervals in x.
2. `sums`: for each key of `run_cell` and each ring a pair of exact fractions [M, P] with |S−M| ≤ P. S is the exact sum, over all cells of the ring in this part that have a plan, of the numbers that the partial sums of `run_cell` enclose, each divided by its divisor. A pair is missing exactly if no cell of the ring in this part has given this key; by the sections of the cell functions the function is then formally 0 on all these cells that have a plan.
3. `quadratic_bound`: for each ring the sum in doubles of the matrices of the pass Q. Each addition loses at most the factor 1−u. Other passes: empty.
4. `pairings`: each cell of this part with a plan was added exactly once. The cells computed again leave no trace.
5. `t_breaks`, `x_breaks`, `chi_class`: those of the grid. The breaks go from 0 to 1 (*test* `orbit/cell_grid.py:95-100`), with a cut-off the classes are monotone (*test* 126-131), without one they are all 0.
6. `n_rechecked`: the number of cells that were computed again with success.
7. If the call returns, `require_float64_products` has passed (:883).
8. *Slabs.* For each cell of this part with a plan, `run_cell` is called once in the dry run (:906) and then once for each slab (:920-922). The slabs are the nodes a, …, min(nt, a+step)−1 in t for a = 0, step, 2·step, …, each with all nx nodes in x. So they cover each node of the cell exactly once. The retest calls it twice more, each time with the whole cell as one slab. The results of the dry run are not used.

The options `only` and `extra` ≠ 0 are not used by any call.

**Computes.** Grid and keys; all plans; `covered`; the share of this part by groups of cells (four groups in each ring, by j mod 4; whole rings if there are more than 2 parts and at least 8 rings for each part); a dry run; the tables. Then for each cell the nodes are cut into slabs in t. After each slab the sums are added.

*The retest* (:928-953). It is done if `chk` > 0, the whole cell is one slab, and the number of the cell is a multiple of `chk` (97), or the cell lies on the first or last ring and has j divisible by 9. The cell is computed twice more, once as planned and once with 3 more nodes in each direction and 3 more samples in each angle that is sampled. All sums and all pairings must agree within the sum of their radii, else the run stops. "Not a number" fails; an infinite radius in a pairing passes. The retest is a sample. It is no argument for the degrees of the other cells, and it does not see the matrices of the pass Q.

**Why.** In the order of the code.
- *7:* :883 runs before a grid is made; if it fails, there is no result. *5:* `CellGrid.__init__`; nothing below changes these lists.
- *1:* `plans` has one entry for each pair (ring i, interval j), so its length, `n_cells`, is the product. Entries are later set to "nothing" (:954), never removed. Each cell belongs to one group (i, j mod 1) or (i, j mod 4), the same rule for all cells, and every group that occurs is in `load`. `deal_cells` gives each group one number, so each cell is in the list of exactly one part, if all parts found the same costs (tested in its effect at :1154-1159). The list is made before cells without a plan are left out.
- *8:* nt ≥ 1, so `step` lies between 1 and nt. The pieces from a to min(nt, a+step)−1 for a = 0, step, … < nt are not empty, do not overlap and give 0, …, nt−1. `at_cell` places the grid on exactly this piece. The dry run (:906) comes before `fill` (:909). A table that was not noted would be computed when it is asked for (page `orbit/cell_grid.md`); this costs only time. On a new ring only tables of the direction t are removed from the memory of the grid (:915-916); they are read again from the stored ones.
- *2:* the key of `run_cell` gets the ring number as last part. By `add_sums`, 2, starting with [0, 0], the pair encloses after each slab the exact sum over the slabs so far; the slabs of a cell add up to the cell (second assumption). An entry exists if and only if an item was given (`add_sums`, 3). Cells without a plan add 0 to the exact sum (first assumption). Each number was tested to be finite and each fault word read (`add_sums`, 1), or there is no result.
- *3:* 0 + B is exact. Each later sum of two numbers ≥ 0 is rounded once and loses at most the factor 1−u; very small sums are exact. An infinite entry or "not a number" stays one of the two. The kernels behind B have run before `add_sums` reads the fault word of the same slab (:926).
- *4:* each slab calls `run_cell` once, and `run_cell` adds the slab to `pairings` once. In the retest `kept` is a new dictionary with the same arrays (:931). Then `pairings` is emptied, so `add_pairing` finds no key and makes new arrays (:552-553); it writes only into the arrays that the dictionary holds at that time. `cell_curl` writes only the number "weight_error". So the old arrays are not touched. The sums of the retest go to a new dictionary (:939-940), its matrix of the pass Q is dropped, and the changed numbers of nodes and samples stand in a copy of the plan (:935-937). At the end `pairings` is emptied and gets the old entries back, "weight_error" too (:943-944).
- *6:* the count grows only behind the test :951. ∎

**Used by.** `defect/defect.py:464`; `adjoint/second_model.py:170`, 210.

**Open.** Nothing.

## `plan_centre` (lines 961-1017)

It plans the pass C for one cell. W₀ is the centre with velocity U, curl ω and the linear terms of the equation in the slots 12, 13, 14; b_l are the forces. The object is

F_c = (slot 11+c of W₀) + R⁻¹·(ω×U)_c + (Σ_l λ_l b_l)_c, c = 1, 2, 3,

a polynomial in κ: F = Σ_e κ^{|e|}·F_e, with one order e = (), (−1), (−1,−1), … for each power. The function computes with formal expressions and whole numbers only.

*Assumptions.* The slots of kind "RL" have the stated meaning, with κ as a formal variable if it moves (*caller*: `orbit/defect_program.py:156-215`); `nonlinear_terms` gives the first two terms of F (*caller*: `orbit/torus.py:75-93`); tuples and largest indices are valid (*caller*: :59-77, `orbit/polynomials.py:88-137`). The forces are 0 on the last ring and where the class is not 0 (*test* `defect/defect.py:422-426`). They are left out if all λ_l are 0 (`defect/defect.py:431`); then their sum is 0.

*Result.*
1. No plan only if neither W₀ nor the forces have a slot; then F = 0. The pass demands a plan on every cell (*test* `defect/defect.py:381`).
2. The orders that can occur are 1, κ, κ², κ³; no higher one, because the slots 12-14 contain κ at most to the third power, the velocity to the first and the curl to the second (`orbit/defect_program.py:102-215`). On cells of class 0 only 1 and κ occur. (For the last ring `checks/data_conditions.py` demands only that these four orders are present; it does not test that there is no higher one.) For each order e that occurs formally: a kernel for |F_e|² and a valid tuple for it. For e = () also the components F_c and the list of those that are not formally 0.
3. On cells of class 0, if some ζ_j and some component of F_() are present: the tuple "z", valid for each F_c·ζ_{j,c} and q̂ times it. If it is missing, the pairings are 0 on the cell, or the class is not 0.
4. N ≥ ⌊d/2⌋+1 nodes in each direction, for all tuples; *test* later at `orbit/cell_grid.py:284-287`.
5. At least 2M+1 samples in each angle, with M ≥ twice the largest index of the velocity keys, and M ≥ the indices of all keys of W₀ (with pressure) and of the forces. |F_e|² has degree at most 2M. With "z" at least M+z+1 and 2z+1. So the means are exact, and the harmonics of ζ are separated.

*What the caller uses:* items 2 to 5 in `cell_centre`. *Used by* `defect/defect.py:431`. **Open.** Nothing.

## `cell_centre` (lines 1020-1079)

**Assumes.**
- The plan is that of `plan_centre` for the same fields. `lam` holds balls for the λ_l. `rows` is not given. *Caller: `defect/defect.py:430-433`; the balls come from exact fractions (361-364).*
- `slot_values`, `forcing_mix` and `torus_samples` give valid balls for the amplitudes, for Σ λ_l b_l and for the values at the samples, if no fault is reported. *Contracts of `slot_values`, `forcing_mix` and `torus_samples` (`orbit/torus.py:96-116`).*
- The velocity slots (< 12) have no key outside `vel_keys`, and these are the first keys in `all_keys`. *`plan_families`, conclusions 3 and 6.*
- The kernels enclose their expressions, and their partial sums enclose the sum. *Caller: `FusedKernel`, `arith/balls.py:510-674`.* The fault word is read later. *Test `orbit/torus.py:145`, called at :926, and :1187.*
- The weights W⁺ (:1024) and W° (:1025) are those of "Words used from here on", with a tuple from the plan; the balls of x, q̂, R enclose the numbers at the nodes, in the same order. *`CellGrid.weights`, `plan_centre`, 2 and 3, `node_symbols`.* The grid stands on the cell with the nodes and samples of the plan, or with more. *Caller: `sweep`, 8.*
- `test_field_analysis`, `analyse_samples` and `pair_with_tests` have the conclusions of their sections. *Caller: :493-537.* With them `add_pairing` needs a limit on the lengths of the rows in a call with a tiny row. *`Audit/Common/Lengths.md`, section 5.*

**Concludes.** Outputs: a list, and two entries of `pairings`.
1. For each block of nodes and each order e of the plan the list has an entry ("sq", e) with divisor ns, the number of samples. Its partial sums divided by ns enclose Σ_n W⁺_n·mean|F_e|² over the block. Together the blocks give every node of the slab once. An order that is not in the plan is formally 0 on the cell.
2. On cells with tuple "z": Σ_n W°_n·mean(F_()·ζ_j) is added to entry (0, j) of "centre_tests", in the sense of `add_pairing`: for a finite radius, up to its loss by small numbers. It is the pairing of the part without κ only. On these cells F also has a part κF_(−1), from the slots 12 to 14; it is not paired here. `cell_tangent` has it in the rows of the tangents, through dβ (:168-169, 452).
3. "weight_error" becomes the larger of its old value and E, if item 2 applies.

By the meaning of W⁺ the sums over cells bound ∫|F_e|² dμ from above, apart from the factor 4π that `norm_from_square` adds. A number that is not finite stops the run in `add_sums` or at :1189. The branch for rows (:1054, :1072-1076) never runs. The memory argument changes only the size of the blocks.

**Computes.** The balls at the samples; the kernel of `plan_centre` with the weight in it; a component of F that is formally 0 keeps the amplitude 0 and the error 0. For the tests, F_c is analysed into the harmonics of the ζ_j and paired there.

**Why.** Let ν run over the nodes of the slab and s over the ns = N₁N₂ samples a_s.
1. *Balls for the kernels.* A kernel of `plan_centre` has as symbols q̂, R, the weight, slots of W₀ and slots of the forces (x occurs only in the form without `rot`). The slots below 12 are sampled with `vel_keys`, the others with `all_keys`. The places c₀ fit both lists, and no key of a slot below 12 is missing in `vel_keys` (`plan_families`, 3 and 6). So `torus_samples` returns balls for the real value of each slot, or of its coefficient of a power of κ, at (ν, a_s). Σ_l λ_l b_l is formed on the amplitudes; this is a linear map, so its samples are those of the sum. The names 0 and 2 in front keep the two groups apart, as in `plan_centre`.
2. *Conclusion 1.* The integrand of the kernel of order e is |F_e|² (`plan_centre`, 2); with the weight, its partial sums enclose Σ_ν Σ_s W⁺_ν·|F_e|²(ν, a_s) over the block, F_e with the exact values. The weight of :1065 is the one with the tuple of this order. |F_e|² is a trigonometric polynomial of degree at most 2M, and each angle has at least 2M+1 samples (`plan_centre`, 5). So no frequency except 0 is a multiple of the number of samples, and the mean over the samples is the mean over the torus. Division by ns gives the claim. The blocks begin at 0, `sub`, 2·`sub`, …, with `sub` ≥ 128, and end at the next beginning or at the last node; they give each node once. An order without a kernel is formally 0 (`plan_centre`, 2).
3. *Conclusion 2.* If "z" is planned, some component of F_() is not formally 0, so the order () has a kernel, and this kernel returns the balls of exactly these components, in the order of `e_slots` (`plan_centre`, 2). `analyse_samples` puts them into new arrays for this block (:1063). A component outside `e_slots` keeps amplitude 0 and error 0; both are exact. `pair_with_tests` with one row then adds Σ_ν W°_ν·(mean over the samples of F_()·ζ_j), ν in the block, to entry (0, j). F_()·ζ_j has degree at most M+z, and N ≥ M+z+1, so this is the mean over the torus. By conclusion 1 of `add_pairing` the blocks add up. The test :503-504 holds, since N ≥ 2z+1.
4. *Conclusion 3* is the last sentence in the contract of `pair_with_tests`; it is called at least once, since there is at least one block.
5. *The part with κ.* On class 0 the velocity and the curl do not contain κ, so κF_(−1) comes only from the slots 12 to 14. It is in the kernel of order (−1), but not in the row of the tests. `cell_tangent` treats it (:168-169, 452).
6. *Not finite.* A value that is not finite in a partial sum fails at `orbit/torus.py:152`. In a row of the tests it makes the pairing not finite (`analyse_samples`), and :1189 stops. The dry run (:1029-1030) returns before anything is stored; only tables are noted. ∎

The small numbers of `add_pairing` concern item 2; see there, Why.

**In Lean.** `cell_centre.contract` (`box.lean`) has conclusion 1 with the step to the integral, lines 1064-1068. The kernel of one order computes balls for (F₁² + q̂F₂² + q̂F₃²)·W⁺ at each node and sample; with 2|k_i| < N_i for all keys the mean over the samples is the mean over the torus; and for weights that bound integrals from above, the sum of these numbers over blocks, nodes and samples, divided by ns, bounds ∫|F_e|² dμ (q̂ ≥ 0). That the partial sums of the kernel enclose the sum is the contract of `FusedKernel.run`; the addition of these partial sums and the division by ns are in `add_sums.contract` (`torus.lean`), which takes the exact addition as a hypothesis. `cell_centre.pairing` (`Audit/Common/BoxCentre.lean`) has conclusion 2, for all blocks and all test fields. Both theorems take the balls of the components of F at the samples as a hypothesis (`F_encl`, `y_encl`). `cell_centre.contract_samples` and `cell_centre.pairing_samples` (`Audit/Common/BoxCentreSamples.lean`) are the same two theorems without it: they build these balls from the calls of `torus_samples` and the formula of each component (Why 1). They take as hypotheses what is not in Lean or belongs to another function: the kernel (`FusedKernel.run`), the middle part of `ball_product`, the roots, the slot values, the conclusion of `forcing_mix` (`cell_centre.MixEncloses`, supplied by `orbit.box.forcing_mix.mixEncloses`, `Common/ForcingMix.lean`), the balls of the nodes and weights, and the samples and largest key indices of `plan_centre`, 5. The program builds the integrand with `weighted_square`, which has no term for a component that is formally 0, and the kernel sorts the two operands of each addition and multiplication (`arith/balls.py:561-562`). So a ball of the kernel can differ from the ball of the formula as written, and `cell_centre.contract` speaks of the formula with an exact ball 0 in the place of a missing component. `cell_centre.contract_formula` (`BoxCentreSamples.lean`) has the conclusions of `cell_centre.contract_samples` for the program's formula (`cell_centre.integrand`): its ball encloses |F_e|²·W⁺ with the operands in any order and the additions in any order and bracketing (`cell_centre.Reordered`). If all three components of an order are formally 0, the program has no kernel for this order (`orbit/box.py:984-985`), and the exact |F_e|² is then 0, so nothing is missing from the sum. `cell_centre.pairing_formula` is `cell_centre.pairing_samples` for rows computed in any such order. That the kernel computes one of these orders is read from the program text, not proved. Conclusion 3 and the plan are not in Lean; conclusion 3 is the larger of two doubles.

**Used by.** The pass C through `sweep`; the results at `defect/defect.py:154`, 158, 165, 268.

**Open.** Nothing.

## `parseval_sums` (lines 1082-1096)

**Assumes.**
- For each slot and each piece of keys: balls that enclose the amplitudes a of the fields 0, …, nf−1. The key numbers handed over are in the same order as the last axis of the pieces. *Caller: `cell_norms` (:1119), `cell_curl` (:1144), from `slot_values` and the velocity keys of the plan.*
- `weight_q(i)` is a ball at each node for a weight w_i. *Caller: :1120, :1145.*
- `parseval_program` gives balls whose sum encloses Σ|a|²·c·w over nodes and keys. *Caller: :285-290.*
- For the use by Parseval: no pair ±k of keys, and a real amplitude at key 0; see `cell_linear`. (Without the second the sum is only an upper bound.)

**Concludes.** One output, a list; nothing else changes. For each field n the entries with key ("sq", (n)) have divisor 1, and their partial sums together enclose

Σ over the chosen slots i, Σ over nodes of w_i·Σ_k mult(k)·|a_{i,k}|².

The numbers mult(k) = 1 or 2 are exact, with low word and radius 0. If no slot is chosen, the list is empty; then there is no key for this field, and it is the callers' task to notice this. If the balls hold a number that is not finite, the partial sum is not finite and `add_sums` stops.

**Computes.** The formula above, for each slot, piece and field one call of the kernel.

**Why.** Each term is one call of `parseval_program`; the statement is its conclusion, added up. ∎

**Used by.** `cell_norms` (:1119), `cell_curl` (:1144).

**Open.** Nothing.

## `plan_norms` (lines 1104-1110)

It plans the pass N: squares |A|² of the forces and adjoint fields. It returns no plan if no field has a slot on the cell; then all are 0 there. On inner rings a plan is demanded (*test* `defect/defect.py:375`, 381). Otherwise it returns the slots and one degree tuple. This is the join, over the slots, of twice the tuple of the slot, plus that of q̂ for the slots 1 and 2. So it is valid for |A_i|² of each field, key by key. N ≥ ⌊d/2⌋+1; *test* later at `orbit/cell_grid.py:284-287`.

*Assumptions.* Valid tuples from `plan_families`, `square_degree` and `join_degrees` (*caller*: :59-77, :207-209, `orbit/polynomials.py:88-106`). The fields carry only velocity slots because the kind is "v". *Used by* `defect/defect.py:447`. **Open.** Nothing.

## `cell_norms` (lines 1113-1120)

**Assumes.** The plan is that of `plan_norms` (*caller* `defect/defect.py:447-448`); balls from `slot_values` and for the nodes are valid (*caller*: :80-104); the assumptions of `parseval_sums`.

**Concludes.** One output, the list of `parseval_sums`. For each field n its sum encloses Σ_nodes W⁺·mean|A_n|². By the meaning of W⁺ this is at least ∫|A_n|² dμ over the cell. The caller multiplies by 4π in `norm_from_square` and gets an upper bound of the L² norm.

**Computes.** `parseval_sums` with the weights W⁺ for slot 0 and W⁺q̂ for slots 1 and 2.

**Why.** Parseval: mean|A|² = Σ_k mult(k)(|A₀|² + q̂(|A₁|²+|A₂|²)). ∎

**Used by.** The pass N through `sweep`; the results at `defect/defect.py:227`, 272, 275.

**Open.** Nothing.

## `plan_curl` (lines 1123-1131)

It plans the pass D: |curl F|² of W₀ and the tangents. There is no plan if no field has a slot, if the class is not 0, or on the last ring. The *test* `defect/defect.py:372-373`, 381 demands that the cells with a plan are exactly those of the inner rings without the last. Otherwise the tuple is the join, over the slots i = 3, 4, 5, of twice the tuple of the slot, plus that of q̂ for i = 4, 5, minus twice that of R. So it is valid for each term of |curl F|² = R⁻²(|o₀|²+q̂(|o₁|²+|o₂|²)). N ≥ ⌊d/2⌋+1; *test* later at `orbit/cell_grid.py:284-287`; that there is no pole on the cell is a *test* there, 267-272.

*Assumptions.* As for `plan_norms`; kind "R" gives the slots 3 to 5 as R times the curl (*caller*: `orbit/defect_program.py:156-215`). If a velocity is present, at least one of the slots 3 to 5 is, else the join has no argument and the run stops. *Used by* `defect/defect.py:450`. **Open.** Nothing.

## `cell_curl` (lines 1134-1145)

**Assumes.** The plan is that of `plan_curl` for the fields W₀, U₁, …, U_k (*caller* `defect/defect.py:450-451`); valid balls from `slot_values` and for the nodes (*caller*: :80-104); the assumptions of `parseval_sums`; R ≠ 0 at the nodes, else the ball of 1/R has no finite radius and the run stops in `add_sums`.

**Concludes.** Outputs: a list, and "weight_error" in `pairings`.
1. For each field n the list has a sum that encloses S°_n = Σ_nodes W°·mean|curl F_n|². With I_n = ∫|curl F_n|² dμ over the cell: (1−E)I_n ≤ S°_n ≤ (1+E)I_n.
2. "weight_error" becomes the larger of its old value and E of this cell.

The caller needs both sides. It divides by 1+E for a lower bound of W₀ and by 1−E for upper bounds of the tangents, and demands E < 1/2 (*test* `defect/defect.py:189-199`). That a sum exists for each field on each ring is a *test* there, 195-196.

**Computes.** The ball W°·(1/R)² at each node; then `parseval_sums` over the slots 3, 4, 5, with the factor q̂ for 4 and 5.

**Why.** Parseval as in `cell_norms`. The integrand is ≥ 0, so ∫|curl F|²(1+e) lies between (1−E)I and (1+E)I. ∎

**Used by.** The pass D through `sweep`; the results at `defect/defect.py:189-199`.

**Open.** Nothing.

## `join_parts` (lines 1148-1183)

This function is exact, but its test is the one supplier for "every cell once". So it is written like a contract function.

**Assumes.**
- There is at least one part. Each part has the conclusions of `sweep`, and of `export_pairings` if it holds pairings. *Caller: `defect/defect.py:517-528` and `checks/data_conditions.py:981-1002` read all 8 parts of a pass from the store; `adjoint/second_model.py:175`, 215 hands over the one part it has just made.* The doubles come back from the store unchanged (hexadecimal text, `defect/defect.py:291-292`).
- `n_cells` is rings times intervals in x. *Caller: conclusion 1 of `sweep`. Test again: `defect/defect.py:521`.* Without it the second half of the test would be skipped.
- An array of suprema is 0 at the cells that are not in its part. *Contracts of `cell_suprema`, conclusion 1 (`orbit/suprema.py:68-125`), and `l3_bounds`, conclusion 3 (`orbit/suprema.py:243-255`).*

**Concludes.** One output, a new dictionary. The parts are not changed. If the call returns:
1. *Test* :1154-1159: each cell (i, j) of the grid is in exactly one part, and all parts have the same breaks, classes and `n_cells`.
2. `sums`: for each key and ring the exact sums [ΣM, ΣP] over the parts. So |S−M| ≤ P for the sum S over all cells of the ring with a plan. The same for each entry of `pairings`, as exact fractions.
3. `quadratic_bound`: the sum of the matrices in doubles, all finite and ≥ 0 (*test* :1179). For each ring at most 8 additions.
4. `suprema`: each array is finite and ≥ 0 (*test* :1164). By the third assumption at most one summand at each cell is not 0, so the sum is exact and holds the value of the part that owns the cell.
5. `weight_error`: the largest of the parts; 0 for a part without one. "Not a number" cannot occur here (*test* `orbit/cell_grid.py:298`).
6. `t_breaks` and `chi_class` of the first part; `n_rechecked`, the sum.

`adjoint/second_model.py` uses only item 1.

**Computes.** Sums of fractions, which are exact; a double is converted to a fraction without error. Sums of doubles in items 3 and 4.

**Why.** The number of cells in the list equals the number of different cells and `n_cells`, and the set is the full rectangle. The rest is addition of the statements of `sweep`. ∎

**Used by.** `defect/defect.py:528`; `adjoint/second_model.py:175`, 215; `checks/data_conditions.py:1002`.

**Open.** Nothing.

## `export_pairings` (lines 1186-1191)

This function only copies. It stands here because it is the supplier of "the pairings are finite and no fault was reported".

**Assumes.** All work of the pass was started before, on the current stream. *Caller: `defect/defect.py:472`, directly after `sweep`.*

**Concludes.** It returns `summary` with two new entries and takes "weight_error" out of `pairings`.
1. No kernel of the pass has reported a fault since the word was last cleared (*test* :1187; conclusion of `raise_if_fault`).
2. "pairings": for each key the two matrices as lists of doubles, exactly as on the card. All their entries are finite (*test* :1189; "not a number" fails).
3. "weight_error": the largest E of the pass, or 0 if none was noted. It is not tested here. It is finite by `orbit/cell_grid.py:298-299`, apart from an overflow in its last rounding, and an infinite value would stop the run at `defect/defect.py:59` or 190.

**Computes, Why.** Two tests and copies. ∎

**Used by.** `defect/defect.py:472`.

**Open.** Nothing.

## `zone_norm` (lines 1194-1203)

**Assumes.**
- `J` is a result of `join_parts`: for each ring [M, P] with |S−M| ≤ P, S ≥ 0. *Caller: `defect/defect.py:90`, the only one, with the results of `defect/defect.py:528`.*
- If a ring of the zone has no sum of the order asked for, the integrand is 0 on this ring. *Caller:* the plan functions leave out only what is formally 0, and `_covered` (`defect/defect.py:367-384`) demands a plan on every cell of the pass. `checks/data_conditions.py:1022-1159` tests once more which orders are present.
- `norm_from_square` returns a ball for √(4π·max(v,0)). *Caller: `orbit/torus.py:177-180`.*

**Concludes.** It returns a ball of the library Arb that contains √(4πV), with V = Σ (M+P) over the rings of the zone that have a sum of this order, V as an exact fraction. Since M+P ≥ S, the upper end of the ball bounds √(4π ΣS). A side effect: the numbers M+P are kept in `J` under the name `by_ring`; later calls use them. Nothing changes the sums between the calls.
- *Test* :1201: the order occurs on some ring of the pass; a wrong name stops the run.
- A ring without a sum counts as 0, without a message. A zone without any ring gives 0.

**Computes.** Exact sums of fractions, then one ball operation.

**Why.** Monotony of the root. ∎

**Used by.** `defect/defect.py:90`, and through it all norms of the stage (142, 154, 155, 158, 165, 174, 227, 236, 268-275).

**Open.** Nothing.

## Other functions

| function | class | remark |
|---|---|---|
| `rounded_rule` (198-201) | proposal | for a degree d the smallest multiple of 4 (`nq`) above ⌊d/2⌋, so at least ⌊d/2⌋+1 nodes; decided by the test `orbit/cell_grid.py:284-287`. The users outside this file reach this test too, because each calls `weights` for every tuple that entered the plan: `orbit/suprema.py:161` at :171 there, `adjoint/adjoint_defect.py:325` at :340, `adjoint/second_model.py:106` at :113, `adjoint/norms.py:113` at :196 |
| `nodes_for` (223-224) | proposal | the same for the largest of several degrees; decided by the same test |
| `leaf_degree` (130-135) | glue | looks up the tuple of a symbol |
| `bytes_per_node` (194-195) | glue | an estimate of memory; it decides only the size of slabs |
| `_parseval_plan` (1099-1101) | glue | packs slots, tuple, nodes and cost for `plan_norms` and `plan_curl`; the nodes are tested at `orbit/cell_grid.py:284-287` |
| `row_operator` (107-127) and `row_operator.real_rows` (115-116) | never called | needs `rows`, and both passes give none (`defect/defect.py:432`, 437-438) |
| `plan_families.joined` (68-69), `plan_families.largest_mode` (71-72) | parts of `plan_families` | join lists of keys; largest \|k₁\| and \|k₂\| |
| `node_symbols.flattened` (101-102) | part of `node_symbols` | shape only |
| `leaf_degree.degree` (132-134) | part of `leaf_degree` | the look-up itself |
| `tangent_program.V` (156-157), `.centre_slot` (159-160), `.slot` (162-163), `.real` (178-179) | parts of `tangent_program` | names of symbols; centre plus variation; mark for a real expression |
| `quadratic_program.sym` (575-578), `.as_real` (580-581), `.rot_product` (588-593), `.product_kernel` (601-602) | parts of `quadratic_program` | symbol or 0; mark for a real expression; ω×v in the stored components; a kernel that never runs |
| `cross_program.sym` (620-621) | part of `cross_program` | name of a symbol |
| `plan_quadratic.degree_of` (644-645) | part of `plan_quadratic` | calls `count_degree` |
| `cell_quadratic.new_buffer` (730-731), `.bind_pair` (742-747) | parts of `cell_quadratic` | array of zeros; gives a kernel the samples of the fields i and l |
| `cell_linear.as_rows` (846-848), `.flatten` (850-851) | parts of `cell_linear` | long real rows and their error; shape only |
| `plan_centre.V` (972-973), `.W_slot` (975-976) | parts of `plan_centre` | name of a symbol; a slot as a polynomial in κ |
