# checks/data_conditions.py

The file holds 29 *clauses*. A clause is a test of the input data, or of stored results of earlier stages. Other pages assume, for example, that a mesh is not too fine, that a degree is not too large, or that a stored number is finite. The clauses test such assumptions, mostly in exact fractions.
*Form.* A clause gets the data folder and the store of results. It returns a truth value, the number of things tested, and a record. The list `CHECKS` (1908-1909) names all 29. The last 24 pass through `_counted` (1416-1424), which turns "nothing tested" into False.
*Where it goes.* `checks/side_conditions.py:714-726` runs each clause once. A clause holds only if its truth value is True and its number is a whole number > 0. The run stops unless every clause holds (690-704, 736-739). An exception inside a clause stops the run too. The records are only written down.
*What other pages may use.* No bound takes a number from this file, and no function calls a clause to get a permission. The stage `side_conditions` runs near the end, after `final` (driver/stages.py:88-93). So a clause supplies an assumption only in this form: "in a run that ends with PASS the clause holds".
*Same data.* The clauses read the files again. **No line of the program tests that these are the files that the earlier stages read.** It is a matter of the glue and taken for granted: `Audit/Common/Assumptions.md`, section 8, N27, and [glue] in the section `side_conditions` of `Audit/checks/side_conditions.md`. Every clause here that reads a data file rests on it. The README of the program (`README.md:44-48`) orders a check of all sums before and after the run.
**Notation.** u = 2⁻⁵³, RN is rounding to the nearest double, "held" means the computed double. ρ is the distance from the axis, z the height, r = (ρ² + z²)^(1/2), t = r/(r + L₀), x = z/r. A *cell* K = [r₁, r₂] × [z₁, z₂] is a square in (ρ, z). The *hold fields* are the k force fields and the k generator fields. Each is a sum over modes (n, l) of splines in (t, x) on a mesh t₀ < t₁ < …, x₀ = 0 < … < 1. *Ring* i is the set t_i ≤ t ≤ t_{i+1}; its radii are r_i and r_{i+1}, with r_i = L₀t_i/(1 − t_i). The stage `holds` compares these fields with a second set of splines, the *hold splines*, on every cell near their support.

## `holds_exact` (lines 34-53)

It turns one number into an exact fraction, or returns None. A fraction and a whole number stay as they are. A double becomes its exact value. A text with the letter x is read as a hexadecimal double; any other text becomes the nearest double of the decimal number, not the decimal number itself. Truth values of Python, infinity, NaN and things that are no number give None. (A truth value of NumPy becomes 0 or 1; none is passed in.) (A hexadecimal text beyond the range of doubles raises an exception, and the run stops.) Nothing is assumed about the input. *What the callers need:* the fraction must be the number that the stage `holds` computed with. This is so because every argument is a double already: knots, half widths and radii come from `holds_mesh`; r_c and β_c are read as doubles (data/read.py:204-205, data/exact.py:14-17); the boxes of the cells are decoded to doubles or fractions (data/read.py:691-703), and data/read.py:841-843 demands that each entry of a box is a double. The reach and the radius of the hold splines are doubles (295; holds/splines.py:225-226). Every caller treats None as a failure: 229-231, 260-261, 272-273, 309-310, 317-319, 388-389. Used by `holds_allowance_verdict` (224-227, 258, 259, 270), `holds_column_verdict` (308, 316) and `holds_root_step_verdict` (387, a record only).

## `holds_sqrt_above` (lines 56-62)

For a fraction q ≥ 0 it returns the fraction s = (⌊n^(1/2)⌋ + 1)/2⁶⁴ with n = ⌊4⁶⁴q⌋. Then s > q^(1/2), and s ≤ q^(1/2) + 2⁻⁶⁴. For q < 0 it returns None. *Reason:* let k = ⌊n^(1/2)⌋ + 1. Then k² ≥ n + 1 > 4⁶⁴q, so k > 2⁶⁴q^(1/2); and k ≤ 2⁶⁴q^(1/2) + 1. Assumed: q is a fraction (*caller*: at 246 it is 1 − x_j² with x_j from `holds_exact`, at 340 a maximum of fractions that starts at 0), and `math.isqrt` gives the exact whole-number root (*specification*: `Audit/Common/Assumptions.md`, section 8, N33). The callers use only "s is not below the root". Used by `holds_allowance_verdict` (246), where it enters the decision and None counts as a failure (247-249), and by `holds_column_verdict` (340), only for the record.

## `check_holdKeys` (lines 173-179)

Its work is done in `holds_key_rows` (113-145), `holds_keys_verdict` (148-170), `holds_used` (98-110) and `holds_space_same` (90-95).

*How a hold field is stored.* A field is a list of scalars. A scalar has a key (j₁, j₂), a name, a spline space in t on [0, 1], a spline space in x on [−1, 1], and coefficients. The part x ≥ 0 of key (j₁, j₂) belongs to the mode (n, l) = (j₁ + j₂, j₂). The part x ≤ 0 belongs, after x → −x, to the *partner* key (j₂, j₁). The key (−j₁, −j₂) is the conjugate one. So one stored scalar can serve two modes, one with each half. A key is *self-paired* if j₁ = j₂ or j₁ + j₂ = 0; then the two halves determine each other.

**Assumes.**
- A coefficient with column c belongs to a spline that lives on x ≥ 0 only, touches x = 0, or lives on x ≤ 0 only, according to c ≥ c₀ + ν, c₀ ≤ c < c₀ + ν, c < c₀. Here c₀ = n_x(p − 1), n_x is the number of x cells on one side, and ν is the number of end values at a knot. *test* data/read.py:496-497 (the columns lie in the space), reached for every hold field through holds/enclosures.py:121. The numbering is that of data/read.py:133-136, 250-265.
- The x breaks are symmetric with 0 in the middle, so that c₀ is the first column at x = 0. *test* holds/enclosures.py:147-151 for the first field of each family, and 189 and 214 for all others.
- ν is the true number of end values. This function does not compare it between scalars. *test* holds/enclosures.py:185-191 for every scalar that a mode uses. For a scalar that no mode uses, its own ν is taken, which is the right one.
- The list of modes is the one that the stage `holds` works with. *data check*: both read the same file with the same conversion (78; holds/splines.py:229).
- A self-paired key stores nothing on x < 0. *test* holds/enclosures.py:201-202. (Used only to say that nothing is lost there; the function does not look at it.)

**Concludes.** Outputs: the truth value, the number of scalars in all hold fields, and a record. The store `HOLDS_CACHE` is filled (144); a second call returns the same numbers. If the truth value is True:
- the force fields are exactly `force_01` … `force_k`, the generator fields exactly `generator_01` … `generator_k`, with the number k of the hold splines, and each field has at least one scalar;
- all scalars of all these fields have the same breaks in t, the same breaks in x, the same order p and the same scales, in t and in x separately. A space that is constant in t or in x is refused. A break or scale that is NaN is refused too, because the comparison is then false;
- every coefficient ≠ 0 belongs to a mode of the list. In detail: if no mode uses the key, all its coefficients are 0. If the key is not self-paired and a mode uses only its half x ≥ 0, then all coefficients with c < c₀ + ν are 0; if a mode uses only the half x ≤ 0, all with c ≥ c₀ are 0. A coefficient NaN counts as not 0.

Branches: if the first force field has not exactly one scalar with key (1, 0) and name `u_r`, line 122 raises an exception, so the run stops; the test for None at 170 is then never reached. A scalar whose entries go beyond the end of the file is refused (139, 152).

**Computes.** Sets, equalities and counts of whole numbers; no rounding. For a mode (n, l) the key is (n − l, l), replaced by its negative unless n > 0, or n = 0 and n − l ≥ 0. If then j₁ < j₂, the mode uses the half x ≤ 0 of the stored key (j₂, j₁); otherwise the half x ≥ 0 of (j₁, j₂). This is the rule of the stage, holds/enclosures.py:170-180.

**Why.** For a self-paired key the rule never gives j₁ < j₂, so only the half x ≥ 0 can be used, and 163 asks the right question. For another key there are four cases (no half, one, the other, both), and 163-169 treat the first three; if both halves are used nothing has to vanish. A spline that touches x = 0 is in both halves, so it is counted on both sides (140-141).

**Used by.** The list at 489, run by checks/side_conditions.py:719-720. The stage `holds` itself makes the same tests while it reads the fields (holds/enclosures.py:207-231). They are needed because `HoldErrors` runs over the listed modes only: a coefficient outside the list would not be seen. The equal breaks are also what lets `holds_mesh` look at one field for each family. The page `holds/enclosures.md` uses the clause a second time, in (D7): the forces and the generators have the same breaks and scales, so the mesh limits that defect/ranges.py:45-61 tests for the forces (called at :302 there) hold for the generators too.

**Open.** Nothing.

## `holds_mesh` (lines 182-198)

**Assumes.**
- All fields of the family have the same breaks and orders as the first one. *test* `check_holdKeys` (152 with 177), and holds/enclosures.py:187-191, 213-216.
- The constants L₀, r_c, β_c are the same for all fields. *test* holds/enclosures.py:163-165; data/format.py:156-159.
- The first field of the family is `force_01` or `generator_01`, the one from which the stage takes its mesh (holds/stage.py:50, holds/enclosures.py:144-149). *test* `check_holdKeys` (120, 177). It has exactly one scalar with key (1, 0) and name `u_r`. *test* holds/enclosures.py:116, 145; otherwise line 187 here raises an exception.
- The breaks t_i increase strictly from 0 to 1, and the x breaks from −1 to 1. *test* data/read.py:143-157, 160-173 (NaN fails), reached for every force and generator field through `half_domain` at defect/reader_check.py:86, 106-107. Symmetry of the x breaks: also holds/enclosures.py:150-151.
- 10 ≤ L₀ ≤ 100. *test* for the forces: defect/ranges.py:74-76, called at :302 there. The generators are not in that call; they have the L₀ of the state (*test* data/format.py:156-159). It excludes overflow in r_i.
- t₁ ≥ 1/1000, so that no very small numbers occur in h_i and r_i. *test* `check_breaks_params`, with defect/defect.py:412-413: the breaks of the force fields are among those of the parameters.

**Concludes.** One output, a table for the family, taken from its first field:
- the breaks t_i, and the breaks x_j ≥ 0; the orders p in t and in x; β_c and r_c. All exact copies. So t_i and x_j increase strictly from 0 to 1;
- h_i, the held half width of ring i, and g_j, the held half width of the x cell j. Each is the exact half width times 1 + θ, |θ| ≤ u (for g_j if g_j ≥ 2⁻¹⁰²¹; a smaller g_j fails the limit S of `holds_allowance_verdict`);
- R_i, the held radii. R_i does not decrease with i. For t_i < 1 it is the exact r_i times 1 + θ, |θ| ≤ 3.1u. For t_i = 1 it is about 10³⁰⁰L₀, finite;
- `last`, the first index with R_i ≥ RN(135 − RN(10⁻⁶)), or the number of breaks if there is none. The number 135 is holds/stage.py:14.

All these doubles, `last` included, are the same as in the mesh with which the stage `holds` works.

**Computes.** With s_i = RN(1 − t_i):
- h_i = RN(s_i − s_{i+1})/2 if t_i ≥ 1/2, otherwise RN(t_{i+1} − t_i)/2;
- g_j = RN(x_{j+1} − x_j)/2;
- R_i = RN( RN(L₀t_i)/s_i ), with s_i replaced by 10⁻³⁰⁰ if s_i ≤ 0;
- `last` by a search in the ordered list R.

**Why.** For t_i ≥ 1/2 the differences 1 − t_i are exact, so both forms of h_i are the rounding of the same number t_{i+1} − t_i. R_i has three roundings, and each keeps the order. The stage does the same operations in the same order (holds/enclosures.py:88-98, 147-149, 152, 159, with holds/stage.py:51). They are differences, products and quotients of doubles, which IEEE 754 fixes. The stage runs under the range monitor (holds/stage.py:43-48), whose operations return the same values and only count (arith/range_monitor_torch.py:193-214 for products and quotients, 231-254 for the functions of `math`).

**Used by.** `holds_allowance_inputs` (205), once for the forces and once for the generators. From there: `holds_allowance_verdict` (285-286), `holds_column_inputs` (294-295) and `holds_piece_inputs` (402).

**Open.** Nothing.

## `holds_allowance_verdict` (lines 218-280)

The stage `holds` evaluates the hold fields at the points of a quadrature rule and allows for the rounding error of these values a fixed fraction, 10⁻⁹, of a bound (holds/enclosures.py:613). This clause tests the sizes on which that allowance rests.

**Assumes.**
- The tables are the doubles of the stage. *caller* `check_holdSampleAllowance` (285-286), which passes on the results of `holds_mesh`.
- The list of modes (n, l) is the one of the stage. *caller* the same, through `holds_modes` (76-78).
- 0 ≤ t_i ≤ 1, and t_i < t_{i+1}. *caller*: section `holds_mesh`. (Used for M_i and N_i, and to read the radii test as a statement about r_{i+1}/r_i.)
- β_c > 0. *test* holds/enclosures.py:163-165. (With a negative β_c the last test below would be empty.)

**Concludes.** Outputs: the truth value; the number of pairs (ring, x cell) of both families plus the number of modes; a record. Write a = p + 1. The *rings used* are those with 3 ≤ i < `last`. If the truth value is True, then for both families:
- all breaks and all half widths are finite; x₀ = 0 and the last x_j is 1; p is the same in t and in x; a ≤ 48;
- there is at least one ring used and one x cell, and `last` ≤ number of rings;
- h_i > 0 for every ring used, and all g_j > 0;
- S ≤ 9·10⁻¹⁰, with
  S = u · (a(a+1)/2) · ( max_i (43 M_i + 4 N_i)/h_i + max_j (40 q_j + 4)/g_j + 12 ).
  Here i runs over the rings used, M_i = max t(1 − t) and N_i = max min(t, 1 − t) over t_i ≤ t ≤ t_{i+1}, and q_j > (1 − x_j²)^(1/2);
- t_{i+1}(1 − t_i) ≤ 2t_i(1 − t_{i+1}) for every ring used. So t_i > 0, t_{i+1} < 1 and r_{i+1} ≤ 2r_i, for the exact radii;
- r_c ≥ 10, and the held radius R_last ≤ 270;
- |n − 2l| · β_c/2 ≤ 1000 for every mode, with the larger β_c of the two families.

A number that is not finite gives None and then a failure. The rings 0, 1, 2 and those from `last` on are not tested. They need no test: there the stage demands that all coefficients are 0 (holds/enclosures.py:194-195).
That these limits are enough for the allowance 10⁻⁹ is not a conclusion here. The argument stands on the page `holds/enclosures.md`, section `cell_errors`, **Why**, items "Samples" and "Where S and S′ come from" (steps 1, 2, 4, 5, 6). It uses the numbers 43, 4, 40, 4, 12 and the limits 48, 2, 10, 270, 1000 as they stand here. All six steps are written out there. It also uses the facts about the pieces that `holds_piece_verdict` tests.

**Computes.** Everything in the list above, in exact fractions of the held numbers. The only rounded numbers are q_j, which is rounded up (`holds_sqrt_above`), and the entries of the record.

**Why.** Let the truth value be True. Then the list of faults is empty (280). Each early end of the loop (231, 235, 243, 249) adds a fault first. So both families went through all lines, and no comparison failed. All comparisons are between fractions or whole numbers. Let m be the number of rings, so there are m + 1 breaks.
- *Finite:* `holds_exact` gives None exactly for a number that is not finite, and 229 refuses None.
- *Rings and cells:* 233 asks for `last` ≤ m, for one x cell, and that some i has 3 ≤ i < min(`last`, m) = `last`. So h_i, t_{i+1} and R_last exist.
- *Ends, order, half widths:* 236, 239 and 241 are the statements themselves.
- *S:* `holds_cell_maxima` (210-215) gives M_i and N_i. For t(1 − t) and min(t, 1 − t) grow up to t = 1/2 and then fall. So the maximum over a ring is 1/4 and 1/2 if 1/2 lies in it, and otherwise the larger end value. q_j > (1 − x_j²)^(1/2) is the contract of `holds_sqrt_above`; None is refused at 247. The divisors h_i and g_j are > 0 by 241. So 251 forms S without rounding, and 252 is S ≤ 9·10⁻¹⁰.
- *Radii:* 254 gives t_{i+1}(1 − t_i) ≤ 2t_i(1 − t_{i+1}), and t_i < t_{i+1} by `holds_mesh`. If t_i = 0 or t_{i+1} = 1, the left side is > 0 and the right side is 0, so the test would fail. Hence both factors on the right are > 0, and division gives r_{i+1}/r_i = t_{i+1}(1 − t_i)/(t_i(1 − t_{i+1})) ≤ 2.
- *r_c and R_last:* 260; a number that is not finite is None and fails there.
- *Phase:* 272-274. An empty list of modes or a β_c that is not finite is a fault. As β_c > 0, the product of the two largest values bounds |n − 2l|·β_c/2 for each mode and each family. ∎

**Used by.** `check_holdSampleAllowance` (286), in the list at 489, run by checks/side_conditions.py:719-720. The limits serve holds/enclosures.py, functions `cell`, `form`, `_quadrature`, and the allowance at 613.

**Open.** Nothing.

## `holds_column_verdict` (lines 302-341)

The hold splines are evaluated on a cell K as polynomials of degree at most d = p + 1 in each variable, with p the order of the hold splines. (This p is not the p of `holds_mesh`.) The clause tests the sizes on which the allowance for these values rests.

**Assumes.**
- p, the radius R_d of the hold splines and the boxes are those of the stage. *caller* `check_holdColumnAllowance` (346) with `holds_column_inputs` (289-299): the same files. The stage takes the same values as doubles (holds/splines.py:225-226, holds/stage.py:28-29).
- `reach` holds R_last for both families. *caller* 294-295; NaN if `last` is beyond the list, and then the clause fails.
- d ≥ 1. *test* holds/splines.py:395: there are p + 1 basis functions, and six of them always occur (holds/splines.py:78-91), so d ≥ 6. (d = 0 would divide by zero and stop the run.)
- `math.hypot` has relative error below 2u. *specification*: `Audit/Common/Assumptions.md`, section 8, L10. (An error up to 9000u would do.)

**Concludes.** Outputs: the truth value, the number of selected cells, and a record. Let M = (1 + 10⁻¹²) · max(R_last of both families, R_d). A cell is *selected* if r₁² + z₁² ≤ M². If the truth value is True:
- d ≤ 12;
- every box in the list has four finite entries;
- every selected cell is a square, r₂ − r₁ = z₂ − z₁ > 0 exactly, with r₂ ≤ 2000 and z₂ ≤ 2000;
- d(d + 1)(80κ + 6)u ≤ 9·10⁻¹⁰ for every selected cell, with κ = (r₂² + z₂²)^(1/2)/(r₂ − r₁);
- there is at least one selected cell and at most 8000.

Every cell that `family_part` of the stage treats is selected. So is every cell on which `columns` of holds/splines.py gives a result: it lies in a square of the hold splines, and the far corner of such a square is within R_d up to rounding (holds/splines.py:146, 403-407). A cell that is not selected is tested only for finite entries. That r₁ ≥ 0 and z₁ ≥ 0 is not tested here; it follows from assembly/index_checks.py:239-241 with assembly/skeleton.py:151-152, since the side is > 0.
That these limits are enough for the allowance of the stage is not a conclusion here. The argument stands on the page `holds/enclosures.md`, section `cell_errors`, **Why**, items "Samples" (the part M₃) and "Where S and S′ come from" (steps 1 to 3). There S′ = d(d + 1)(80κ + 6)u, with the numbers 80 and 6 and the limit d ≤ 12 as they stand here. It also uses the facts about the pieces that `holds_piece_verdict` tests.

**Computes.** Fractions only. The test with κ has no root: with w = 9·10⁻¹⁰/(d(d + 1)u) − 6 it demands w ≥ 0 and κ² ≤ (w/80)². The numbers at 337 and 340 are for the record.

**Why.** The stage treats K if the held distance H of (r₁, z₁) from 0 is below R′ = max(R_last, R_d) of the family (holds/enclosures.py:760-761; holds/merge.py:45-50). The exact distance is at most H/(1 − 2u) < R′(1 + 3u) ≤ M, because 10⁻¹² is about 9007u. So K is selected.

**Used by.** `check_holdColumnAllowance` (346), in the list at 490, run by checks/side_conditions.py:719-720. The limits serve holds/enclosures.py, functions `cell_errors`, `_quadrature`, `weights_of_pieces` (the fixed amounts at 550-553), and holds/splines.py, function `columns` (380-456). The number of cells enters the sum over cells at holds/columns.py:79.

**Open.** Nothing.

## `check_splineLevels` (lines 377-382)

The hold splines live on squares of side H/2^level, H their root step. The function builds the list of these squares again, by the constructor of `SplineTree` with the arguments that the stage uses (361; holds/splines.py:225-226); only the numbering of the spline functions is left out. It returns True if every level lies between 0 and 20, together with the number of squares and a record. The levels are proposed with rounded logarithms and distances (holds/splines.py:141-147), but the test is made on the proposed whole numbers themselves, which are the ones the stage works with. So no accuracy is assumed, only that both stages get the same list. If they did not, nothing would be lost: the constructor makes the same test itself (holds/splines.py:156-158), and with an empty list it raises an exception. That the squares are the true ones is tested elsewhere: each cell must be an exact dyadic square of the root step (holds/splines.py:396-407), and the cells must fill the area of the squares (holds/columns.py:63-66). The function also compares the root step with the side of the big square of cells (385-393: is the quotient a power of 2?). This result is only written into the record (381); it does not enter the truth value, and nobody relies on it. *Used by* the list at 490, run by checks/side_conditions.py:719-720. What is used: there are at most 21 levels. So at most 21 terms are added when the hold splines are evaluated on a cell (holds/splines.py:356, 380-456).

## `holds_piece_inputs` (lines 396-430)

*Pieces.* To integrate over the part of K in ring i and x cell j, the stage covers it by *pieces*. A piece is given by an interval [a, b] for one coordinate v and by two sides, lower and upper, for the other coordinate w. (Kind 0: v = z, w = ρ. Kind 1: v = ρ, w = z.) A side is a constant c, a line c·v, or an arc (c² − v²)^(1/2). Pieces of kind 2 use polar coordinates; they occur only at the origin.

**Assumes.**
- The two tables are the meshes of the stage. *caller of this file*: section `holds_mesh`. The mesh is built again from them with the class of the stage (408).
- R_d and the boxes are those of the stage. The same files, read as doubles (403-404; holds/splines.py:225-226, holds/stage.py:28-29).
- `math.hypot` gives the same double for the same arguments here and in the stage `holds`. *Specification: `Audit/Common/Assumptions.md`, section 8, L10; source of Python 3.13: `math.hypot` is Python's own code, made only of operations with one possible result, and it does not look at the processor. So the bits are the same with the same Python program; the certified run used one container image for all stages.* That the list made here is then the list of the stage is taken for granted (N27 (c) there). All other operations that decide the list are fixed by IEEE 754. (Inverse sines occur only for pieces at the origin, holds/covers.py:55-67. Those have kind 2, and the verdict refuses them.)

**Concludes.** Outputs: a list, also kept in `HOLDS_CACHE` (429). For each family and each cell that the stage treats and that reaches beyond (1 − 10⁻⁹)R₃, the list contains every piece that the stage forms for this cell before it halves any. One entry holds:
- the family, the box, and D, the held distance of the corner (r₂, z₂) from 0;
- the piece itself: i, j, kind, a, b, and kind and constant c of each side;
- the held values of both sides at v = a and at v = b, computed with the function of the stage. An arc with c ≤ v gives −∞;
- R_{i+1} if 3 ≤ i < `last`, otherwise None.

Special entries, which the verdict refuses: one if R_last, R_d or R₃ is not finite (the family is then skipped), and one for each box with an entry that is not finite.
The list may contain more pieces than the stage uses, because the stage drops those with i ≥ `last` on cells without a spline column (holds/enclosures.py:597). This can only make the test stricter.
If `pieces` raises an exception (holds/covers.py:78-87, 105, 162), the run stops, as it would have in the stage.
Nothing is said here about a cell that meets the field but that the stage leaves out. The rule at 413 and 419 is the stage's own comparison, without margin, so this function cannot notice it; see the page of `holds/enclosures.py`, `family_part`, and row 3 of `LIMITS.md` (on this data it does not occur, section 0 there).

**Computes.** For each family R′ = max(R_last, R_d). A cell is taken if hypot(r₁, z₁) < R′ and hypot(r₂, z₂) > RN(R₃ · RN(1 − 10⁻⁹)). Then the function `pieces` of holds/covers.py:70-125 is called with the option "slivers", as in the stage.

**Why.** The stage chooses its cells by the same rule: holds/enclosures.py:760-761 is line 413 with the first half of 419, and 560 is line 414 with the second half. holds/merge.py:45-50 demands that all cells of that rule were treated. For each of them the stage calls the same function with the same arguments (561, here 422). The monitored operations of the stage, `hypot` included, return the same values (section `holds_mesh`). So the results are the same.

**Used by.** `check_holdPieces` (486).

**Open.** Nothing.

## `holds_piece_verdict` (lines 433-481)

**Assumes.**
- The entries are those of `holds_piece_inputs`. *caller* `check_holdPieces` (486), the only one.
- `math.hypot` has relative error below 2u. *specification*, L10, as for `holds_column_verdict`.
- The constant c of a line is ≥ 0. It is a quotient of numbers ≥ 0 (holds/covers.py:90-103), since 0 ≤ x_j ≤ 1. *caller*: section `holds_mesh`.
- D₀ ≥ 10⁻¹². The coordinates of a box are 0 or of size in [10⁻¹², 10¹²] (holds/covers.py:78), and r₂, z₂ are not both 0, since line 419 asks hypot(r₂, z₂) > RN(R₃·RN(1−10⁻⁹)) > 0. *caller*: section `holds_piece_inputs`.
- A side of a piece that is not polar has the kind 0, 1 or 2 (holds/covers.py:96-107). A polar piece (:67) has the kind 2; its sides have the kinds 0, 3 or 4. *caller*, the same.
- An arc of a piece that is not polar has a radius 0 or in [10⁻¹⁰⁰, 10¹⁰⁰]. The radius is r_i(1 − 10⁻¹³) or r_(i+1)(1 + 10⁻¹³), rounded, for a radial cell [r_i, r_(i+1)] (holds/covers.py:21, 86, 98, 103, 107). The knots up to the last but one are 0 or in [10⁻¹², 10¹²] (:78), and the box lies inside them (:84). *caller*, the same.

**Concludes.** Outputs: the truth value, the number of entries, and a record. If the truth value is True, then there is at least one piece in a ring 3 ≤ i < `last`, no special entry occurs, and for every piece, with D₀ the exact distance of (r₂, z₂) from 0:
- the kind is not 2 (no polar piece), and a ≥ 0. `pieces` writes only the kinds 0, 1 and 2 (holds/covers.py:67, 96, 101), so the kind is 0 or 1;
- for both sides, c, the values at a and b, and D are finite. So an arc has c > a and c > b;
- |side value| ≤ 2(1 + 10u)D₀ for all v in [a, b];
- for an arc: c ≤ 2.05(1 + 4u)D₀, and its exact value is ≥ 0.4899c for all v in [a, b];
- in a ring 3 ≤ i < `last` also: b ≤ (1 + 10⁻⁹)R_{i+1}, every arc radius c ≤ (1 + 10⁻⁹)R_{i+1}, and the held side values w at a and b satisfy 0 ≤ w ≤ (1 + 10⁻⁹)R_{i+1}. These are exact comparisons with the held radius R_{i+1}.

The stage later halves the pieces (holds/enclosures.py:624-635). The halves have the same sides and lie in the same [a, b], so all this holds for them.
Not tested: that the lower side is below the upper one, and that the sides are ≥ 0 outside the rings used. That the pieces cover K is the subject of the page of `holds/covers.py`.

**Computes.** The three comparisons in a ring (446, 453, 457) are made in fractions. The others use rounded quotients: the largest RN(|w|/D) ≤ 2, the largest RN(c/D) ≤ 2.05 over arcs, the least RN(w/c) ≥ 0.49 over arcs. For c = 0 the last quotient is replaced by −∞, a failure. D = 0 would raise an exception. No NaN can enter a maximum or a minimum, because 464-466 sorts out numbers that are not finite first.

**Why.** Each quotient has one rounding and D an error below 2u; this gives the factors 1 + 4u and, with the rounding of w, 1 + 10u. For an arc the test gives w ≥ 0.49(1 − 2u)c, so c² − v² ≥ 0.24c². (Boxes and radii are 0 or lie in [10⁻¹², 10¹²], holds/covers.py:78, so the squares neither overflow nor vanish.) Hence the held arc value has a relative error below 6u, and the exact one is ≥ 0.4899c. Between a and b: a constant does not change; c·v grows with v; an arc falls, as v ≥ 0. So each side stays between its values at a and b.

**In Lean.** `checks.data_conditions.holds_piece_verdict.contract` (definition in `checks/data_conditions_holds.lean`). If the truth value is true: there is a piece in a ring and no special entry; every piece has a kind that is not 2 and a ≥ 0; and every piece that is `Made` has the other conclusions above. `Made` says: the held values are formed by `boundary_value`, |D − D₀| ≤ 2u·D₀, D₀ ≥ 10⁻¹², the side kinds are 0, 1 or 2, the constants of lines are ≥ 0, and the radii of arcs are 0 or in [10⁻¹⁰⁰, 10¹⁰⁰] (the assumptions above). A polar piece with a side of kind 3 or 4 is not `Made`; so the statement that no piece is polar does not use `Made`. Not in Lean: the other two outputs, `holds_piece_inputs`, and the halving of the pieces.

**Used by.** `check_holdPieces` (486), in the list at 491, run by checks/side_conditions.py:719-720. The conclusions serve holds/enclosures.py: `_bounds` (448, no polar piece), `weights_of_pieces` (545-547, the tangent of an arc), `_quadrature` and `_majorants`.

**Open.** Nothing.

## `_fraction` (lines 505-527)

It turns one number into an exact fraction, or returns None. It differs from `holds_exact` in two points: a decimal text becomes the decimal number itself, not the nearest double, and a text p/q the fraction; and only fractions, whole numbers, doubles and texts are accepted, everything else gives None, also the truth values of NumPy. A double becomes its exact value; a hexadecimal text becomes the double it denotes; infinity, NaN and texts that are no number give None. (A hexadecimal text beyond the range of doubles raises an exception.) Nothing is assumed. In this part of the file all arguments are doubles, so the two readings of a decimal text play no role: the breaks of the parameters are read as doubles (data/read.py:1166-1167), and the breaks of a part are stored as hexadecimal doubles and read back without change (defect/defect.py:291-292, 311-312). Used by `_list` (531), where None makes the test fail, by `_grids_test` (596-599), after the same numbers have passed `_pair`, and by `_couplings_test` (615).

## `_pair` (lines 542-556)

For two lists t₀, …, t_m and x₀, …, x_q it returns a truth value, the two lists as fractions, and a record. The truth value is True exactly if
- each list has at least two entries, all finite, and increases strictly from 0 to 1 (`_list`, 530-535);
- t₁ ≥ 1/1000, 1 − t_{m−1} ≥ 1/100000 and 1 − x_{q−1} ≥ 4/10000;
- and, if the third argument is True, the first list has at most 300 entries and the second at most 100.

All comparisons are exact; the doubles at 550-553 are for the record. Nothing is assumed about the lists. The first point says that the intervals between neighbours cover [0, 1] once, without gap or overlap. The second keeps the grid away from t = 0, t = 1 and x = 1, where the factors 1/r, 1/(1 − t) and 1/(1 − x²) become large. Used by `_params_test` (560, third argument True) and by `_grids_test` (585, third argument False).

## `check_breaks_params` (lines 565-566)

The clause applies `_pair`, with the limits 300 and 100 on the lengths, to the breaks in t and in x that the parameter file gives (`_params_test`, 559-562). It returns True exactly if all conditions of `_pair` hold; the number returned is the number of breaks. Assumed: the breaks are the doubles that the stage `defect` uses; *caller*: `data.params` is the table that the stage uses too (defect/defect.py:391, 412-414). The same limits are tested in doubles at defect/ranges.py:167-172 (called at 318-319), and order and ends at data/read.py:1168-1170, so this clause is an exact second test. *Used by* the list at 650, through 1424, run by checks/side_conditions.py:719-720. What is used: at most 299 cells in t and 99 in x before the grid is refined, and the distances from t = 0, t = 1 and x = 1. They enter the limits for sizes and for lengths of sums on the pages of defect/ranges.py and orbit/box.py.

## `check_breaks_passes` (lines 608-610)

The stage `defect` runs nine *passes* over a grid of cells in (t, x), and each pass is split into 8 parts (defect/defect.py:31-32). Each part stores the breaks of its grid. The clause reads all 72 parts and returns True exactly if
- the planned units of the stage are exactly these 72 (571-574). Otherwise the list of grids stays empty, and the clause fails;
- the grid of every part satisfies the conditions of `_pair`, without the limits on the lengths;
- the parts of one pass have the same grid;
- every break of the parameter file is a break of the pass, in t and in x.

The number returned is the number of parts. All comparisons are exact.
Assumed: the stored breaks are those of the grid that the part worked on. *caller*: orbit/box.py:956-957 stores the lists of the grid object, and these lists are the ends of its cells (orbit/cell_grid.py:89-94). Assumed: the parts read are the files of the finished stage; *test* driver/store.py:178-212, through `_read_parts` (975-983) and `_stored` (14-22).
What is used: the cells of a pass cover [0, 1] × [0, 1] without gap or overlap, and every part speaks of the same cells. That each cell is worked on exactly once is not tested here, but at orbit/box.py:1154-1159 and defect/defect.py:521-522. The equal grids are also tested there (orbit/box.py:1156-1158). For the two passes S and F, whose grid in t is finer, defect/defect.py:523-527 compares only the breaks in x between passes; this clause and orbit/box.py cover their breaks in t.
*Used by* the list at 650, through 1424, run by checks/side_conditions.py:719-720.

## `check_couplings_normal` (lines 624-625)

It tests the k×k matrix c of the couplings, given as exact fractions, with exact comparisons (`_couplings_test`, `:613-621`). **A pass means:** k is a whole number > 0, c has k rows of k entries, each entry is a finite number, and each entry is 0 or has size ≥ 2⁻¹⁰²² (`:494`). So, if an entry is not above the largest double, the double nearest to it has a relative error of at most u, and it is 0 only if the entry is 0. There is no upper limit here. An entry that is too large for a double already stops the reader (`data/read.py:772`, the change to a double raises an error), and |c| ≤ 1000 is tested at `defect/ranges.py:250-252`. The reader of the data makes the same test each time it reads the parameters (`data/read.py:776-780`), so this check can hardly fail after a successful run. The matrix is the one that the program uses: `data/read.py:1132-1133` hands out the doubles and the exact numbers from the same file.

How a pass is demanded, for this check and for all others whose name begins with `check_`: if the number of tested items is 0, the result counts as "false" (`_counted`, `:1416-1421`, and for every check `checks/side_conditions.py:722-723`). The stage `side_conditions` calls each check once (`checks/side_conditions.py:714-726`, call at `:683`) and stops without a result if one is false (`:690, 704`, again at `:736-739`). Nobody catches this. The stage runs after the stage `final` (`driver/stages.py:88-93`). So a false condition does not stop the earlier stages, but then the run as a whole has no result.

**Used by.** `CHECKS` (`:1908`), called at `checks/side_conditions.py:720`. The property is needed where the doubles are used: `adjoint/adjoint_stage.py:90`. **Open.** Nothing.

## `check_a_omega_le` (lines 646-647)

For each cell of the mesh and each class of blocks the tables of the weights hold five lower bounds. The third one is called b_ω here (the program says `a_omega`). There are two tables, the base table and the low table. The function takes this row from both (`_a_omega_tables`, `:628-632`) and compares it with 80000 (`_a_omega_test`, `:635-643`; limit `:502`). **A pass means:** both rows have at least one entry, and every entry is finite and ≤ 80000. "Not a number" and ±∞ fail. The tables are changed to 64 bits first. That is exact for 32 and 64 bits, and the low table is tested to have 64 bits (`data/read.py:903`). These entries are all values of b_ω that the program uses, because `ModeWeights.all_cells` changes only other rows (`cells/mode_weights.py:33-43`). The lower limit b_ω ≥ 0 is not tested here. It is tested at `weights/tail.py:416, 422, 432` and at `checks/mode_rule.py:51`.

**Used by.** `CHECKS`, as described under `check_couplings_normal`. The property is needed by `_pair_test` (`weights/tail.py:331-334`), called at `weights/tail.py:417` and `checks/clauses.py:463`. It subtracts b_ω from a computed number, and the rounding error of this difference is covered only if b_ω is bounded. **Open.** Nothing.

## `_number` (lines 673-697)

It turns a stored value into an exact fraction, or returns nothing. A fraction and a whole number stay what they are. A finite double, also in the form in which the store writes it (`driver/store.py:439`), gives its exact value. Text in hexadecimal form gives the exact value of the double that it names. Other text is read as an exact decimal number or quotient, without rounding to a double. A truth value, "not a number", ±∞, text that cannot be read, and every other type give nothing. Hexadecimal text of a number beyond the largest double raises an error that is not caught; then the check stops, and there is no pass. The function assumes nothing. What the callers use: if a fraction comes back, it is exactly the stored number. **Used by.** `_projected_test` (`:714`), `_prefactor_test` (`:839`). **Open.** Nothing.

## `check_projected_conditions` (lines 735-737)

The stage `defect_projected` computes in 8 parts the projection of the defect of the state. It adds fixed allowances for its rounding errors. These allowances are large enough only if five numbers are small. Each part has stored its own five numbers (`defect/projected.py:541-545`), and this check reads them again.

**Assumes.**
- The stored numbers describe the computation. *Caller: `projected_defect`, `defect/projected.py:541-545`, conclusion 5 of its section; stored unchanged at `defect/projected_stage.py:76-79`.* κ is a bound for a relative rounding error on one piece, computed itself with rounding and with constants counted by hand. That κ is large enough is not concluded here, and not in the section `rounding_per_bound` either. On `Audit/defect/projected.md` the sections `piece_moments` and `piece_rules` conclude it, with proofs by hand: they need at most 0.64κ and 0.21κ, together 0.85κ. It rests on library bounds, which are named there.
- The files are those that the stage wrote. *Test `driver/store.py:178-190`, by checksum.*

**Concludes.** It returns "true or false", the number of parts read, and a report. A pass means: the stage has exactly 8 parts with different names, and for each part the five numbers are there, are finite, and satisfy exactly
- 0 < κ ≤ 4·10⁻⁸;
- 1 ≤ number of pieces on one cell ≤ 2300;
- tilt ≤ 1000, degree ≤ 60, q ≤ 10 (no lower limit).

"Not a number", ±∞ or a missing number fails. A part without pieces has κ = 0 and fails.

**Computes.** Exact fractions (`_projected_read`, `:700-703`; `_projected_test`, `:706-732`; limits `:655-659`). The limit for κ is the decimal number 4·10⁻⁸. The computation itself uses the double next to it, which is larger by less than 10⁻²⁴.

**Why.** For each number the largest value over the parts is compared with the limit, and each part must have been read.

**Used by.** `CHECKS`, as described under `check_couplings_normal`. The same limits are already required during the computation (`defect/projected.py:408-416, 424`, called at `:546` and `:558`), so this is a second test of the same stored numbers. The property is needed for the allowances in `piece_moments` and `projected_bound` (for example `defect/projected.py:829, 866-869`).

**Open.** Nothing.

## `_exponent_scan` (lines 750-798)

The stage `bounds_second_model` stores the second model field on each cell (i, j) of a mesh in [0,1]², with breaks t₀ < t₁ < … for the radius and x₀ < x₁ < … for the angle. For each harmonic and each of 24 amplitudes it stores a polynomial with coefficients C and four exponents (p_t, p_s, p_d, p_q). The amplitude is t^p_t (1−t)^p_s D^(−p_d) Q^(2p_q) times the polynomial, with D = L₀²t² + r_c²(1−t)² and Q = √(1−x²).

**Assumes.**
- The names in a row file are the column numbers 0 ≤ j < n_x of the mesh. *Caller: `bounds/cell_polynomials.py:402-404`, with the columns of `:306`; the section of `cell_polynomial_unit` concludes it.* The scan does not compare j with n_x.
- The files are those that the stage wrote. *Test by checksum: `:770` and `driver/store.py:178-190`.*

**Concludes.** It returns a record, and keeps it for the next call with the same store. The record has:
- `cells`, the number of cells found, and `expected` = (number of t-intervals)·(number of x-intervals);
- `mesh_ok`: there is at least one unit, and all units have bit for bit the same mesh and the same L₀, r_c, N_t, N_x;
- `rows_ok`: the units together have each radial row exactly once;
- `faults`: a list. It has an entry if the rows of a unit do not agree with its name, if a cell has exponents and no coefficients, if the shapes are not (h, 24, 4) and (h, …), or if an exponent is not finite;
- `rows`: the set of all different exponent vectors, as exact doubles;
- `axes`: the largest length of each of the last two axes of C, and `widest`: the largest product of the two;
- `tb`, `xb`, `meta`: the mesh and the four constants of the last unit.

A cell on which no harmonic is active has no entry in its row file (`bounds/cell_polynomials.py:306`). It is not counted, so then `cells` < `expected` and the checks fail, although nothing is wrong. This is on the safe side.

If `mesh_ok` and `rows_ok` hold, `faults` is empty and `cells` = `expected`, then every cell of the mesh was read exactly once, and `rows`, `axes`, `widest` cover all of them. The scan itself demands nothing: the callers test these four conditions (`:810`, `:862-863`). Cells with a fault are missing in `rows`, `axes` and `widest`.

**Computes.** Reading and counting only. Of C only the shape is read (`_member_shape`, `:740-747`), so nothing is said about its values.

**Why.** Names in one file are different from each other. So with each row once, the cells found are different, and their number equals n_t·n_x only if none is missing.

**Used by.** `check_exponent_sums` (`:821`) and `check_prefactor_range` (`:873`). **Open.** Nothing.

## `_exponent_sum` (lines 801-804)

For a set of exponent vectors it returns the largest value of |p_t| + |p_s| + |p_d| + 2|p_q|, in exact fractions, or nothing if the set is empty. The factor 2 is there because Q enters with the power 2p_q. The entries must be finite, otherwise there is an error and no result. *Test `:787`: only finite vectors enter the set.* **Used by.** `_exponent_test` (`:809`) and `_prefactor_test` (`:856`); both treat "nothing" as a failure. **Open.** Nothing.

## `check_exponent_sums` (lines 819-821)

It tests the record of `_exponent_scan` (`_exponent_test`, `:807-816`; limits `:662-663`) with exact numbers. **A pass means:** every cell of the mesh of the second model was read exactly once and without fault; on each cell, for each harmonic and amplitude, |p_t| + |p_s| + |p_d| + 2|p_q| ≤ 147; and each amplitude has at most 10⁴ stored coefficients. It assumes the contract of `_exponent_scan`. An empty record and exponents that are not finite fail. The limit 147 is tested again for each cell that the cell models load (`models/cell_models.py:150`). Sharper limits hold too: 20 for the sum, by `_prefactor_test`; and at most 2500 coefficients, because the numbers of nodes satisfy N_t + N_x ≤ 100 (`bounds/cell_polynomials.py:268`). **Used by.** `CHECKS`, as described under `check_couplings_normal`. The property is needed where `models/cell_models.py` forms the powers and the sums over the coefficients with rounding. **Open.** Nothing.

## `_prefactor_test` (lines 830-868)

This is the whole content of the check `check_prefactor_range` (`:871-873`). Notation as in `_exponent_scan`.

**Assumes.**
- Contract of `_exponent_scan` (s is its record). *Caller `:873`.*
- The program uses on a cell [a, b] the N nodes (a+b)/2 + ((b−a)/2)·cos((2i+1)π/(2N)), 0 ≤ i < N, with N = N_t for t and N = N_x for x. *`affine_node` and `chebyshev_zeros`, `bounds/cell_polynomials.py:63-71`: their sections on `Audit/bounds/cell_polynomials.md` conclude it. (There the node is −cos(…): the same set, in the other order.)*
- The stored exponents are those that the program used at the nodes. *Test `bounds/cell_polynomials.py:351-354`.*
- 3.14159265358979 < π. *Standing fact.*

**Concludes.** It returns "true or false", the number of cells, and a report. A pass means:
1. L₀ and r_c are finite and > 0; N_t and N_x are whole numbers > 0.
2. Both meshes are finite, strictly increasing, and lie in [0,1] (`:835, 844-847`). (That they begin with 0 and end with 1 is not tested here.)
3. Every cell was read once, without fault. The lengths of the axes of C are at most N_t and N_x.
4. At each node of each cell: t ≥ 2⁻⁴⁵, 1−t ≥ 2⁻⁴⁵, Q ≥ 2⁻⁴⁵, and 2⁻⁴⁵ ≤ D ≤ 2⁴⁵.
5. For each harmonic and amplitude |p_t| + |p_s| + |p_d| + 2|p_q| ≤ 20.

From 4 and 5: at each node the exact factor t^p_t (1−t)^p_s D^(−p_d) Q^(2p_q), and each product of some of its four powers, lies between 2⁻⁹⁰⁰ and 2⁹⁰⁰. If a constant or a break is missing or not finite, or a mesh has fewer than two breaks, the result is "false" with count 0.

**Computes.** Exact fractions; the only approximation is the lower bound for π. With θ = 3.14159265358979/(2N) let g(N) = θ²/2 − θ⁴/24 (`_node_gap`, `:824-827`). The tested numbers are
- t: t₀ + (t₁−t₀)/2 · g(N_t) ≥ 2⁻⁴⁵;
- 1−t: 1 − t_last + (last step)/2 · g(N_t) ≥ 2⁻⁴⁵;
- Q²: 1 − X² ≥ 2⁻⁹⁰ with X = x_last − (last step)/2 · g(N_x);
- D: min(L₀, r_c)²/2 ≥ 2⁻⁴⁵ and max(L₀, r_c)² ≤ 2⁴⁵.

**Why.** g(N) ≤ 1 − cos θ ≤ 1 − cos(π/(2N)) ≤ 1, so each node keeps the distance (b−a)/2 · g(N) from both ends of its cell. In the first cell this gives the bound for t. In the later cells t ≥ t₁, which is larger. The same holds for 1−t and x at the last cell; x ≥ 0 gives x² ≤ X². For D: ½ ≤ t² + (1−t)² ≤ 1. The four numbers t, 1−t, D, Q have |log₂| ≤ 45, and 45·20 = 900.

**Used by.** `check_prefactor_range` (`:873`), in `CHECKS` as described under `check_couplings_normal`. Item 2 and item 5 are needed in `bounds/second_model_suprema.py`; item 5 also in `finite_log2_bounds` (`:1523-1543`), with the bounds of item 4 at the nodes. During the computation the program itself tests that its prefactors lie between 2⁻⁵⁰⁰ and 2⁵⁰⁰ (`bounds/cell_polynomials.py:326-329`).

**Open.** Nothing.

## `_exact` (lines 936-954)

It turns a value into a fraction, or returns nothing. A fraction stays what it is. A finite double, or hexadecimal text, gives the exact value of the double. Decimal text and quotients are read exactly, however large. "Not a number", ±∞, a truth value of Python and unreadable text give nothing. A truth value of NumPy is not recognised and gives 0 or 1 (`_number` refuses it); no caller hands one over. Any other value goes through a double first. So a whole number above 2⁵³ in size is **rounded**; its sign stays right. This is the difference to `_number` (`:673`), where whole numbers stay exact. No caller hands over such a whole number: *callers `:959, 965, 1006, 1207, 1287`* give fractions, doubles, or text from the stored results. A whole number or hexadecimal text beyond the largest double raises an error that is not caught, so there is no pass. What the callers use: a fraction that comes back is exactly the stored number, and "nothing" counts as a failure. **Used by.** The five lines just named. **Open.** Nothing.

## `_positive` (lines 957-960)

True exactly if `_exact` gives a number, and this number is > 0. So "not a number", ±∞, a missing value, 0 and negative numbers all give "false". It assumes only the contract of `_exact`; a rounded whole number keeps its sign, so the answer is right for these too. **Used by.** The checks of the stored sums: `:1073, 1092, 1198, 1222, 1226, 1230, 1236, 1244, 1365, 1392, 1397`. **Open.** Nothing.

## `_present` (lines 1017-1019)

A stored sum is a pair (M, r) of fractions; it stands for the interval [M−r, M+r]. The function gets a table of such sums and a key. **It is true exactly if** the key is in the table and M + r > 0, computed exactly (`_ball_positive`, `:963-966`). The pairs are those that `join_parts` has formed (`orbit/box.py:1167-1169`).

The second condition says very little. `add_sums` adds 10⁻³⁰⁰ to each radius (`orbit/torus.py:156`). So a sum that is there passes even if all its terms are 0. In effect "true" means: at least one cell of the ring has added a term under this key. It does not mean that all cells of the ring did, and not that the field is different from 0. That all cells were visited is tested elsewhere: `defect/defect.py:367-384` (each cell has a plan) and `orbit/box.py:1154-1159` (the parts have each cell once).

**Used by.** `_k1`, `_k2`, `_k4_faults`, `_k5`: `:1034, 1036, 1040, 1057, 1058, 1062, 1068, 1076, 1138, 1144, 1148, 1158`. **Open.** Nothing.

## `check_sums_k1` (lines 1321-1323)

This paragraph holds for the checks k1 to k7. The stage `defect` runs nine passes over the cells of the orbit mesh, called C, D, H, S, F, T, Q, L, N. A *ring* is one radial interval of the mesh. It is *inner* if the cut-off function of the moving frame is 0 on it (class 0, R ≤ R_m), otherwise *far*; the first ring is inner, the last one is far (*test `orbit/cell_grid.py:126-131`*). For each ring n a pass stores *sums*: enclosures of the integral over the ring of the square of one field, up to a common factor. In the passes C and T the name of a sum has an *order*: (−1,…,−1) with a entries for the coefficient of κ^a, with an additional i for the coefficient of κ^a·q_i. Later `zone_norm` (`orbit/box.py:1194-1203`) adds the sums over some rings. It demands only that the order occurs on some ring of the pass. **A ring without a sum counts as 0, without a report.** So a missing sum would make an upper bound too small. These checks are the test against that.

They join the 8 parts of each pass with the same function as the stage (`_joined`, `:996-1008`; `orbit/box.py:1149-1183`). The rings and classes come from the first part of pass C. The stage has tested that they are the same in all passes except S and F (`defect/defect.py:523-527`). The orders are written by hand in the checks (`:922-926`). If a name changed in the program, the check would fail, not pass.

**Concludes (k1, pass C: the defect of the state, as a polynomial in κ).** A pass means (`_k1`, `:1022-1046`):
- There is an inner ring, and a far ring other than the last one.
- On every ring the sums of the orders 1 and κ are there. On every far ring, also the last one, those of κ² and κ³ are there too.
- All rings of one class have the same set of orders. The last ring is left out of this comparison; for it only the four orders 1, κ, κ², κ³ are demanded.
- Each sum of this kind that is stored, of whatever order, has M + r > 0.

"There" is meant as in `_present`. This does not test that no order above κ³ occurs. If there were one, it could be missing on the last ring without a report. By the formulas there is none: the linear terms have at most κ³ (section of `DefectFormulas.slots`, page of `orbit/defect_program.py`), and in the product curl × velocity (`orbit/torus.py:75-93`) the curl has at most κ² and the velocity at most κ (same section, *Powers of κ*).

**Computes.** Search in the tables. No rounding.

**Why.** The definition of the test.

**Used by.** `CHECKS`, as described under `check_couplings_normal`. The property is needed in `defect_bounds` (`defect/defect.py:154-158, 160-162, 165`), where the norm for each order is taken ring by ring, and for the order 1 in `norms_bounds` (`defect/defect.py:268`).

**Open.** Nothing.

## `check_sums_k2` (lines 1326-1328)

Pass T treats the k tangents, that is, the terms of the defect that are linear in one parameter q_i. Rings, orders and the reason for the check: see `check_sums_k1`.

**Concludes.** A pass means (`_k2`, `:1049-1081`), for k > 0:
- On every ring and for each i < k the sums of the orders q_i and κq_i are there. On every far ring also those of κ²q_i and κ³q_i.
- There is a far ring other than the last one. If an order κ^a q_i with a ≥ 1 occurs for one i on one such ring, then it is there for all i, on all rings of the same class, and on the last ring.
- On every ring there is a k×k matrix of pairings of the k linear terms with each other, and the middles of its diagonal are > 0. The other entries and the radii are not looked at. That all are finite is tested at `orbit/box.py:1189`.

"There" is meant as in `_present`.

**Computes.** Search in the tables. No rounding.

**Why.** The definition of the test.

**Used by.** `CHECKS`, as described under `check_couplings_normal`. The property is needed in `defect_bounds` (`defect/defect.py:140-150, 155, 174`) and in `norms_bounds` (`defect/defect.py:236, 270`). The stage itself tests the matrices only for rings that have a sum for q₀ (`defect/defect.py:145-147`).

**Open.** Nothing.

## `check_sums_k3` (lines 1331-1333)

Pass Q treats the terms that are quadratic in the parameters q. Rings: see `check_sums_k1`. **A pass means** (`_k3`, `:1084-1094`): there is a ring; on every ring there is a k×k matrix of upper bounds of the quadratic terms, all entries finite and > 0; and the table of pairings of the quadratic terms with the chosen adjoint fields has k rows, a first row of length k·p, and only radii > 0. Here p > 0 is the number of adjoint fields chosen in the parameters. The lengths of the other rows are not compared; they are equal, because the table comes from one rectangular array (`orbit/box.py:1190`). Nothing is rounded. A radius > 0 shows that the entry was formed at least once, because `add_pairing` adds 10⁻²⁹⁰ each time (`orbit/box.py:554`). **Used by.** `CHECKS`, as described under `check_couplings_normal`. The property is needed for the function `quadratic` (`defect/defect.py:97-108`, which itself tests that no ring is missing) and for `second_order` (`defect/defect.py:242-259`). **Open.** Nothing.

## `check_sums_k4` (lines 1336-1343)

Pass N gives the norms of the k force fields and of the k adjoint fields. Such a field can be exactly 0 on some rings. There no sum is stored, and this is right. So the check must know on which rings the field acts. Rings and the reason for the check: see `check_sums_k1`.

**Assumes.**
- Each row number I that goes into `_entities` (`:1112`) lies in its space: 0 ≤ I < N(p−1)+ν, for a space with N cells, order p and ν end values at a knot. This function does not test it. *Test `data/read.py:497`, for every stored entry of a field. The stage `format` reads all force and adjoint fields in this way (`data/format.py:113, 40-42`), and `final.py:155-162` demands that it passed.* (The test at `data/read.py:296` is not enough: for a key with j₁ = j₂ or j₁ + j₂ = 0 the reader drops the entries with x < 0 before it. They do enter here. This can only make more rings acting, so the check can become stricter, not weaker.)
- The basis function with row number I is 0 outside the cells that `_entities` gives. *Contract of `_entities`, conclusion 2, `Audit/data/read.md`.* The program finds the active cells with the same function, so this check would not see an error there. The argument on that page does not use this check.
- The coefficients read here are those of the computation. *The same reader is used, `data.field_index` and `data.field_entries` (`:1099-1100`).*

**Concludes.** Call a ring *acting* for a field if one of its coefficients is not 0 and the support of the radial basis function of this coefficient meets the interior of the ring. (For the space of constants every ring is acting.) On a ring that is not acting the field is exactly 0. A pass means, for k > 0:
- For each adjoint field the sum is there on every inner ring and on every acting far ring.
- For each force field the sum is there on every acting ring, and on at least one ring.

"There" is meant as in `_present`. So on an acting far ring one cell with a term is enough. That a cell without a plan carries the field 0 is concluded in the section of `plan_norms` (`orbit/box.py:1104-1110`). It is needed, because for this pass the stage tests the plans only on the inner rings (`defect/defect.py:374-382`).

**Computes.** The supports are compared with the ring as exact fractions (`_acting_rings`, `:1097-1119`). The rest is a search in the table (`_k4_faults`, `:1132-1152`).

**Why.** Outside the supports of its basis functions with coefficient ≠ 0 the field is 0. So a missing sum on a ring that is not acting is the right value 0.

**Used by.** `CHECKS`, as described under `check_couplings_normal`. The property is needed for three norms of `norms_bounds`: the adjoint fields on the inner rings (`defect/defect.py:227`) and on the far rings (`defect/defect.py:275`), and the force fields on all rings (`defect/defect.py:272`).

**Open.** Nothing.

## `check_sums_k5` (lines 1346-1348)

Pass D gives the integrals of the square of the curl, for the state (number 0) and for the k tangents (numbers 1 to k), on the inner rings. Rings: see `check_sums_k1`. **A pass means** (`_k5`, `:1155-1159`): there is an inner ring, and on every inner ring the sum of each of the k+1 fields is there, in the sense of `_present`. Nothing is rounded. The stage itself makes the same test, without the sign (`defect/defect.py:195-196`). For the state a missing ring would only make a lower bound smaller, which is harmless. For the tangents it would make an upper bound too small. **Used by.** `CHECKS`, as described under `check_couplings_normal`. The property is needed for the lower bound of the gradient (`defect/defect.py:192-199`). **Open.** Nothing.

## `check_sums_k6` (lines 1351-1355)

Three passes store suprema or L³ integrals for single cells: F (the state for R ≥ R_m, ten quantities), S (the tangents, velocity) and H (the tangents, L³ of the gradient).

**Concludes.** A pass means (`_k6`, `:1177-1189`; `_suprema_present`, `:1162-1165`; `_cell_entries`, `:1168-1174`):
- Pass F has exactly the ten expected quantities, no other. Each is finite on all cells, and its largest value is > 0. `norms_bounds` adds up the powers κ, κ², κ³ and counts a quantity that is not stored as 0 (`defect/defect.py:209-216`). By this check these are exactly the velocity with κ² and κ³ and the gradient with κ³. That they are really 0 is concluded in the section of `plan_families` (`orbit/box.py:59`, item 2): a power without entry is exactly 0.
- Pass S has for each tangent and each cell of its mesh a number, finite and > 0. Pass H has the same for its mesh. The shapes are compared with the two meshes (`:1353, 1183-1185`).

In pass S each visited cell gets at least about 10⁻¹⁴⁰ (`orbit/suprema.py:117-119`), and a cell that was not visited keeps the value 0. So "> 0" shows that each cell was visited for each tangent. In pass H nothing is added, and a cell that was not visited keeps the value 0 too (`orbit/suprema.py:223, 239, 243-255`); so "> 0" shows the same there. That pass F has every far cell is not tested here, but at `defect/defect.py:203-207`.

**Computes.** Comparisons of doubles, exact. "Not a number" and ±∞ fail.

**Why.** The definition of the test.

**Used by.** `CHECKS`, as described under `check_couplings_normal`. The property is needed in `norms_bounds` for the four bounds of `defect/defect.py:219-224`: a cell with the value 0 would be lost in the maximum or in the sum without a report.

**Open.** Nothing.

## `check_sums_k7` (lines 1361-1368)

This check looks at pairings: integrals of a term of the defect against an adjoint field, each stored as a middle and a radius. The weights of the integration carry a relative error E, one number for each pass.

**Concludes.** A pass means, for k > 0 (`_k7`, `:1201-1210`; `_radii_positive`, `:1192-1198`):
- Four tables are there with the right shape: state × adjoint (1×k, pass C), tangent × adjoint (k×k, pass T), linear terms × adjoint (2k×k, pass L), κ-terms × adjoint (k×k, pass L). All radii are finite and > 0.
- The derivatives dβ_i of the speed are given for exactly i = 0,…,k−1, and each is finite and not 0. So the terms with κ were treated.
- E is there, finite and > 0, for the passes C, T, Q, L, D (`:1358, 1364-1365`). E is the largest value over the 8 parts (`orbit/box.py:1182`). So this shows that at least one part has noted an error, not that each part did.

**No upper limit for E is tested here.** The tests of the shape use the first row only; the tables come from rectangular arrays (`orbit/box.py:1190`).

**Computes.** Comparisons of exact numbers. No rounding.

**Why.** The definition of the test. A radius > 0 shows that the entry was formed at least once, because `add_pairing` adds 10⁻²⁹⁰ each time (`orbit/box.py:554`). A missing E would have been stored as 0 (`orbit/box.py:1188`) and fails here. "Not a number" cannot be hidden in the maximum over the cells: each term is tested to be finite and ≥ 0 (`orbit/cell_grid.py:298-300`).

*An upper limit for E.* `add_pairing` (`orbit/box.py:540-557`) needs none. The estimate of the losses by very small numbers needs one. It does not come from this check: the page `Common/Lengths.md`, section 2, derives it by hand from the interpolation theorem that the program uses.

**Used by.** `CHECKS`, as described under `check_couplings_normal`. The property is needed in `norms_bounds`: E times the product of the two norms is added to the radius of each pairing (`defect/defect.py:229-237, 250-252`), so there a larger E only makes the bound weaker. For pass D the stage tests E < 1/2 itself (`defect/defect.py:189-190`).

**Open.** Nothing.

## `check_sums_k8` (lines 1371-1374)

Let k be the number of tangents. The function looks at the merged summary of the stage `defect`. It returns true only if k > 0 and all numbers of this list are present in the right number, finite and > 0:

- F_tangent, U_sup, gradU_L3, res: k numbers each;
- far_sup, far_gradL3, x_far, x_star, x_centre, x_inner, x_star_box, gradW_lower;
- the radii of the balls pair_F0 (k), pair_Fe (k²), pair_b (k²) and m2 (k rows of k(k+1)/2 balls).

The stored texts are read as exact fractions (`_exact`), so nothing is rounded. A missing number, NaN or infinity gives false. The other outputs are the number of tested entries and the names of the faults.

*Assumption:* this is the summary that `final.py` uses. *Supplier: both read it with the same function, which compares the checksum of the file (`driver/store.py:178-192`, `:239-241`; `final.py:806`).*

*What a pass gives.* The test can fail: a bound that is exactly 0 is written as 0 (`defect/defect.py:57-62`). Such a 0 would be the sign of a sum that was never filled. `gradW_lower` is a lower bound (`defect/defect.py:199`); for it the test says that this bound is > 0. Together with `defect/ranges.py:151-157`, `:315` the numbers in the list lie in [10⁻¹⁰⁰, 10¹⁰⁰]. Nothing is said about their correctness as bounds. Not tested here: terms_all, terms_pi, x_star_pi, x_star_box_pi, kappa_bound, and the middles of the balls. No function names this clause as supplier. It is called by `condition_clauses` (`checks/side_conditions.py:719`) and demanded at `checks/side_conditions.py:690`, `:704` and `:736-738`.

## `check_sums_k9` (lines 1377-1408)

This is the same kind of test for the stages `adjoint` and `norms`. k is the number of tangents. The function returns true only if k > 0 and all of the following hold.

1. *Adjoint.* Each unit stores a table of sums with k rows. The tables of all units are added in doubles. In the sum, the columns 0 to 7 (the names are at `adjoint/adjoint_defect.py:33-34`) are finite and > 0 in every row. Column 8 is so in the first `rows_with_sharper_drift` rows. Column 9 is not tested.
2. *Norms, table of the L³ numbers.* The tables of all units, one under the other, have one row for each cell of the grid. They have k columns, and one more for the second model if the route is "S0". In a passing run it is (`final.py:185-187`). All entries are finite and > 0.
3. *Norms, summary.* Every list of numbers, the numbers far, g3, beta, and gradWs_L3 for the route "S0", are finite and > 0.

*The rounding in 1 does no harm.* Every table is finite and ≥ 0 (test `adjoint/adjoint_defect.py:666-668`). A rounded sum of numbers ≥ 0 is 0 only if all of them are 0, and an infinite sum gives false.
*The number of rows in 2* is compared with the number of cells only. That each cell occurs exactly once is tested by `cover`, called at `adjoint/norms.py:333`.

*What a pass supplies.* The merge of the norms needs that no row of the table in 2 is missing (page `adjoint/norms_stage.md`, section `merge`). The clause gives the number: all units have the same number N of grid cells, and their tables together have exactly N rows of k+1 numbers (1394-1396). It does not say which row belongs to which cell; that is the contract of `evaluate` in `adjoint/norms.py`.

*What part 3 does not show.* The merge writes RN(RN(a(1+10⁻¹⁴)) + 10⁻³⁰⁰) for each number a, after a test that a is finite and ≥ 0 (`adjoint/norms_stage.py:96-99`). So a = 0 is stored as about 10⁻³⁰⁰ and passes, and part 3 can fail only if an entry is missing or is no number. Example: an adjoint whose sums in the stage `norms` are all 0. Nobody needs more: `final.py` asks only that these numbers are ≥ 0 (`final.py:540-542`, `:553`, `:584`), and missing cells are excluded by `cover`. But this clause must not be cited for "the norms of the adjoints are not 0".

The clause is called and demanded at the same lines as `check_sums_k8`. The other outputs (the number of tests, a record) decide nothing except that the number must be > 0.

**Open.** Nothing.

## `finite_double` (lines 1429-1436)

**Assumes.** The argument is a fraction, a whole number, a double, or a text (hexadecimal double, quotient p/q, or decimal). *Callers:*
- line 1570: L₀ and r_c, hexadecimal texts written by `encode` (`driver/store.py:38-39`);
- lines 1609, 1643, 1645: the entries of the tables τ_l^π and τ_l, fractions (`data/read.py:1144-1145`);
- lines 1615, 1646: the factors of the cells, numbers of the JSON file `cells.json`, which are doubles (test `data/read.py:841-843`);
- line 1444: hexadecimal texts, "inf" and "nan" of the stored records.

**Concludes.** One output, a double.
- A hexadecimal text and a double give exactly the number that they stand for. A whole number gives the same if it is a double.
- A fraction gives the same double as `float` of this fraction in the program (`data/read.py:847`). This is what `finite_tau_faults` needs. It does not matter there whether the double is the nearest one.
- The texts "inf" and "nan" give infinity and NaN. The callers must test for them; lines 1454, 1610 and 1617 do. At line 1570 nobody tests, but an L₀ or r_c that is not finite makes line 1550 fail.
- A decimal text gives the nearest double, and infinity if the number is too large. No caller gives one.
- A text that is no number, and a fraction, whole number or hexadecimal text that is too large for a double, raise an error. Nobody catches it, so the stage `side_conditions` stops.

**Computes.** The double nearest to the value. The four cases (hexadecimal text, text with "/", other text, no text) are decided in this order.

**Why.** The conversion from hexadecimal is exact. For a fraction this function and the program call the same conversion on the same fraction, so the results agree.

**Used by.** Lines 1444, 1570, 1609, 1615, 1643, 1645, 1646.

**Open.** Nothing.

## `check_geometryRecords` (lines 1510-1520)

The function reads two kinds of stored test results. The stage `geometries` writes one record for each local geometry of a cell: a name, the list of failed tests, and three numbers (the largest relative allowance of the compared matrices; the smallest quotient of two energies, at most 1; the largest relative allowance or difference of an energy; `count/conformity_geometry.py:647`, `:727-729`). The stage `conformity` writes one summary for each level. The function returns true only if there is at least one record and at least one level, all three numbers of every record are finite, no record has a failed test, and no level summary contains an infinity or NaN at any depth. The comparisons are exact. The other outputs are the number of tested objects and a record.

*Assumptions.* All records are read. *Supplier: the lists of units of the two stages (lines 1465, 1506). That the records are those of all geometries of the run is tested at `count/geometry_stage.py:94-95`.*

*What a pass gives.* It adds "finite" to the two stages. These demand themselves that no test failed (`count/geometry_stage.py:97`, `count/conformity.py:165`, `:176`). The numbers are results of tests with random fields. They enter no bound. The three numbers are maxima and minima formed before; a NaN that was lost in such a maximum is not seen here. The page of `count/conformity_geometry.py` uses one consequence: an infinite radius in an energy matrix passes the comparison there, makes the third number infinite, and so fails here. No line compares the three numbers with a limit. The clause is called and demanded at the same lines as `check_sums_k8`.

## `finite_log2_bounds` (lines 1523-1543)

*Notation.* A cell of the mesh is [t_i, t_(i+1)] × [x_j, x_(j+1)] in [0,1]². With n nodes in one direction the Chebyshev nodes are m + h·cos((2ν+1)π/(2n)), ν = 0, …, n−1, where m is the middle and h the half width. t_a < t_b and x_a < x_b are the first and the last exact node; if n = 1 they are equal. D(t) = L₀²t² + r_c²(1−t)². A row of exponents is (p₀, p₁, p₂, p_q). It stands for the prefactor t^(p₀) (1−t)^(p₁) D(t)^(−p₂) (1−x²)^(p_q).

**Assumes.**
- `t_ends`, `x_ends` are the doubles that `finite_node_ends` (1554-1558) forms for the end nodes. Each differs from the exact node by at most 9u. *Caller: `finite_factor_items` (1578, 1583), passed on at 1549; the bound 9u is shown under Why.*
- t_a ≥ 2⁻⁴⁵ and 1 − t_b ≥ 2⁻⁴⁵, and the mesh increases and lies in [0,1]. *Data check: `_prefactor_test`, lines 844-846 and 850-858, for the outermost nodes in exact fractions; the inner nodes lie between them.*
- 1 − x_b² ≥ 1.2·10⁻⁸. *Data check: 1 − x² ≥ 4·10⁻⁴ for every inner point of the x-grid (`checks/clauses.py:867-868`). This grid contains the mesh (`bounds/second_model_suprema.py:736`). In the last cell 1 − x_b ≥ 10⁻⁴(1 − cos(π/198)), since there are at most 99 nodes in x (`bounds/cell_polynomials.py:268`).* The clause `prefactor_range` alone gives only 2⁻⁹⁰.
- 10 ≤ L₀ ≤ 100 and 10 ≤ r_c ≤ 200. *Data check: `defect/ranges.py:74-76`, applied to the field `surrogate` (`defect/ranges.py:298-303`). From this field L₀ and r_c are read (`bounds/cell_polynomials.py:398`) and stored without change (`:270`, `:406`).*
- The exponents are finite, in rows of four. *Data check: lines 783-789.* |p₀| + |p₁| + |p₂| + 2|p_q| ≤ 20. *Data check: line 860.*
- 2p_q is a whole number. *Caller: the exponents are written at `bounds/cell_polynomials.py:353-354`. They are sums, differences and minima of the exponents of the leaves (`bounds/traced_modes.py:103-146`), and these are whole numbers or ±½ (`bounds/traced_modes.py:32-39`, `:168-172`; `bounds/cell_polynomials.py:31-35`). Tested again for the cells that the models load: `models/cell_models.py:140`.* The rounding at line 1534 is then exact.
- The logarithms (NumPy and C library) have an absolute error of at most 10⁻³, the cosine one of at most 8u, squares of arrays a relative error of at most 8u, and so has the square `(1 - t_m) ** 2` of a single number at line 1531. *Specification: `Audit/Common/Assumptions.md`, section 8, L7 and L10 (≤ 5u for the logarithms, ≤ 3u for the cosine and for a power of a single number, u for the squares of arrays). NumPy's `log2`: L7; on processors with AVX512, as in the certified run, two trials (≤ 1.02u), otherwise the manual of the GNU C library. The logarithm and the cosine of the C library: its manual. Squares of arrays: one rounded product, source of NumPy 2.5.5.* An error of 10⁻³ in each logarithm does no harm here.

**Concludes.** One output, a list of seven pairs (low, high) of arrays, with one entry for each row of exponents. The pairs belong to
1. t^(p₀), 2. (1−t)^(p₁), 3. D^(−p₂), 4. the product of 1 and 2, 5. the product of 1, 2 and 3, 6. (1−x²)^(p_q), 7. the whole prefactor.

For every t in [t_a, t_b] and every x in [x_a, x_b], so at every node of the cell, the exact base-2 logarithm of the quantity lies in [low − 1.2, high + 1.2]. If a number is NaN, the comparison of the caller fails (1550).

**Computes.** For a function g the range over the cell, from the values at the ends. With ℓ_t = log₂t, ℓ_s = log₂(1−t), ℓ_D = log₂D, ℓ_q = log₂(1−x²), all in doubles at the held nodes:
- 1: [min, max] of p₀ℓ_t over the two nodes; 2: the same for p₁ℓ_s
- 3: [min, max] of −p₂·min ℓ_D and −p₂·max ℓ_D. The minimum and maximum run over the two nodes, and over t_m = r_c²/(L₀²+r_c²) if t_m lies between them
- 6: [min, max] of 2p_q·ℓ_q/2 over the two nodes
- 4, 5, 7: sums of the lower and of the upper ends

The held nodes are RN(m̂ ∓ RN(ĥ·ĉ)), with m̂ = RN(a+b)/2, ĥ = RN(b−a)/2 and ĉ the cosine of RN(π̂/(2n)).

**Why.** *Exact part.* Powers of t, 1−t and 1−x² are monotone. D is a parabola with its minimum at t_m. By rounding, t_m can lie in [t_a, t_b] and be left out by the comparison at 1530. Then it is within 20u of an end, and D there differs from the minimum by (L₀²+r_c²)(20u)², which is far below the errors that follow. *Nodes.* m̂ is wrong by u/2, ĥ by u/4, ĉ by at most 12u, and ĥ ≤ ½; with the two last roundings the error is below 9u, and 10u for 1−t. *Logarithms.* 10u ≤ (10/256)·2⁻⁴⁵, so ℓ_t and ℓ_s are wrong by at most 0.0575 + 10⁻³. D ≥ 50 has a relative error below 10⁻¹¹ and 1−x² one below 2·10⁻⁷; so ℓ_D and ℓ_q are wrong by less than 0.0011. *Sum.* The weights are |p₀|, |p₁|, |p₂|, |p_q|, together at most 20: 20·0.0585 = 1.17. The roundings of the products and sums stay below 10⁻¹¹.

**In Lean.** `checks.data_conditions.finite_log2_bounds.contract` (`checks/data_conditions.lean`), for one row of exponents: for every t in [t_a, t_b] and x in [x_a, x_b] the seven pairs are finite and the base-2 logarithm of each quantity lies in [low − 6/5, high + 6/5]. Assumed: the points under Assumes, with the specifications as `LogSpec`, `SquareSpec` and `RintSpec` (`np.round` leaves a whole number of size ≤ 100 unchanged). `finite_node_ends.contract` proves the 9u of the end nodes, for 0 ≤ a ≤ b ≤ 1, 1 ≤ n ≤ 10⁶ and a cosine with error ≤ 8u (`CosSpec`). Not in Lean: the arrays of rows, and `finite_factor_items`.

**Used by.** `finite_factor_outside`, line 1549.

**Open.** Nothing.

## `check_divisionFactors` (lines 1586-1601)

**Assumes.**
- The contract of `finite_log2_bounds`, with its assumptions.
- `finite_factor_items` (1561-1583) yields every stored array of exponents, with the end nodes of its own cell. *Caller: line 1589. The units are those of the plan of the stage with "rows-" in the name (1565-1567). The rows are the files listed as written by the unit (1573-1575). The cell number is part of the name of the array (1581).*
- Every cell of a row has an array of exponents. *Data check: clause `exponent_sums`, line 810 (number of cells found = number of cells of the mesh), for the same files.* This function itself tests only the rows.
- All units use one mesh. *Data check: line 794.*

**Concludes.** Outputs: a truth value, the number of rows of exponents, and a record. If the value is true, then:
- at every node of every stored cell each of the seven quantities of `finite_log2_bounds` lies in [2⁻¹⁰⁰², 2¹⁰⁰²]. So it is inside the range [2⁻¹⁰²², 2¹⁰²⁴) of normal doubles;
- each radial row 0, …, N−1 occurs in exactly one unit, and N is the same for all units.

If a logarithm is infinite or NaN, the row counts as outside, and the value is false.

**Computes.** For each row of exponents the test −1000 ≤ low and high ≤ 1000 for all seven pairs (`finite_factor_outside`, 1546-1551), and then the test that the rows are complete.

**Why.** By the contract of `finite_log2_bounds` the exact logarithms lie in [−1001.2, 1001.2].

**Used by.** `condition_clauses` (`checks/side_conditions.py:719`); demanded at `checks/side_conditions.py:690`, `:704`, `:736-738`. No function names it as supplier. Where the program divides by the prefactors, it tests the two factors in t and in x itself: each lies in [2⁻⁵⁰⁰, 2⁵⁰⁰] on the active cells (`bounds/cell_polynomials.py:326-329`). The readers of the exponents form the prefactors from sums of logarithms and have their own test (`models/cell_models.py:232-233`) or bound the powers one by one (`bounds/second_model_suprema.py:327-332`). So this clause is an additional test.

**Open.** Nothing.

## `finite_tau_faults` (lines 1604-1628)

*Notation.* v_l are the numbers τ_l^π, the weights of the rows in the projected defect. f_K is the factor of the cell K. T_l and f_K are held as doubles, and w_K = RN(f_K·(1+2⁻²²)).

**Assumes.**
- `rows` contains all v_l and `factors` contains (K, f_K) for all cells. *Caller: `check_tauNormal` (1641), from `finite_tau_inputs` (1633-1634): the whole table and all cells of `cells.json`.*
- The stage `defect_projected` uses the same doubles. *Caller of that stage: T_l and f_K are formed at `data/read.py:846-847` with the same conversion (contract of `finite_double`), and w_K by the same product at `defect/projected_stage.py:43`. IEEE 754 gives the same result.*

Nothing is assumed about size.

**Concludes.** Three outputs: a list of faults, the number (rows + 2·cells) of tested entries, and a truth value that says that both lists are not empty. If the list of faults is empty and the value is true, then:
- all T_l, f_K, w_K are finite and ≥ 2⁻¹⁰²²;
- for all l and K, exactly: T_l·w_K ≥ 2⁻¹⁰²² and 2·T_l·w_K < 2¹⁰²⁴.

So T_l·w_K < 2¹⁰²³. Hence RN(T_l·w_K) ≤ 2¹⁰²³ is finite and has a relative error of at most u. The stage multiplies it by 1 or 2 and by 0 or 1 (`defect/projected.py:873-874`, and `:613-614` with the largest w_K of some cells). These products are exact if they are finite. That the double of RN(T_l·w_K) is finite does **not** follow; see Why.

**Computes.** Each T_l, f_K, w_K is compared as an exact fraction with 2⁻¹⁰²² and 2¹⁰²⁴, after the test that it is finite; so infinity and NaN are faults. Then two exact comparisons: min T · min w ≥ 2⁻¹⁰²² and 2 · max T · max w < 2¹⁰²⁴. The factor 1+2⁻²² is a double.

**Why.** All numbers are > 0, so the least and the largest product come from the extremes. For a product in the normal range RN has relative error at most u.

*A mistake in the program that gives no wrong bound in a run that ended with PASS.* The upper test does not exclude an overflow. Example: T = 2¹⁰²³(1−2⁻⁵²) and f = 1−2⁻²²+2⁻⁴⁴+2⁻⁵². Then w = 1+2⁻⁵², and T·w = 2¹⁰²³(1−2⁻¹⁰⁴), so 2T·w < 2¹⁰²⁴ and the test passes. But RN(T·w) = 2¹⁰²³, and twice this number is infinite. A wrong bound does not come out. A sum with an infinite weight is infinite or NaN. Then either x_π is not finite and `defect/projected_stage.py:115` stops the run, or the minimum at `defect/projected.py:879` takes the other of two bounds, which is formed without that sum. The test 2·max T·max w ≤ 2¹⁰²³ would be enough. A copy of the data files (its checksums agree with the list that came with it) has max v_l = 400.0002 and max f_K = 1. The largest row weight read in the certified run is also ≈ 400.0002 (`LIMITS.md`, section 0). So on this data the case does not occur.

**In Lean.** `checks.data_conditions.finite_tau_faults.contract` (`checks/data_conditions.lean`), with the doubles T_l and f_K as inputs (the conversion `finite_double` is not modelled): if the list of faults is empty and both lists are not empty, then the number of tested entries is as above, all T_l, f_K, w_K are finite and ≥ 2⁻¹⁰²², and for all l and K: T_l·w_K ≥ 2⁻¹⁰²², 2·T_l·w_K < 2¹⁰²⁴, T_l·w_K < 2¹⁰²³, and RN(T_l·w_K) is finite, ≤ 2¹⁰²³, with a relative error ≤ u. Not in Lean: the products by 0, 1 and 2 in `defect/projected.py`, the mistake under Why, and the recorded comparison of `check_tauNormal`.

**Used by.** `check_tauNormal`, line 1641, which returns "no fault and both lists not empty". That clause is called and demanded at the same lines as `check_divisionFactors`. The conclusion is needed by `projected_defect` and `projected_bound` (`defect/projected.py:452`, `:817`).

*The recorded comparison.* `check_tauNormal` also compares, place by place, the numbers T_l with the row weights τ_l of the count, both as doubles (1642-1643). The answer `equal_to_tau_rows` is written down, but **not** demanded. If it is "true", then T_l ≤ RN(400·(1+2⁻¹⁹)): `final.py:212` tests τ_l ≤ τ(1+2⁻¹⁹), and the clause `tau_value` asks τ = 400 (`checks/clauses.py:22, 341-349`). With f_K ≤ 1 (`count/count.py:143`, demanded at `final.py:215`) every T_l·w_K is then below 401, and in that run neither the overflow under Why nor the warning under Open can occur. If it is "false" or missing, nothing follows.

**Open.**
- **[warning]** (Row 28 of `LIMITS.md`.) No line gives a smaller upper limit for T_l·w_K. The factors f_K are at most 1 (`count/count.py:143`, demanded at `final.py:215`), but the numbers v_l have no limit. `final.py:258-260` asks only that the stage used this table, that it has the right length, and that it is > 0. In the quotients at `final.py:578-580` a common factor of the table cancels. The page of `defect/projected.py` (section `projected_bound`) needs a limit, because products that are too small for a double are lost there. By its estimate 10⁸⁰ is enough under its mesh condition (M), and 10¹⁸⁰ under the stronger condition (M′); no line tests either condition. No test gives a limit. On this data the largest product is about 400, far inside. The program does not demand it.

## `check_paperScalars_within` (lines 1677-1680)

It forms again, with the functions of `final.py` and at the same precision, enclosures of 18 numbers of the last inequalities (`checks/side_conditions.py:316-333`). It returns true only if all 18 are present and the exact upper end of each enclosure is ≤ the decimal number printed in the paper (`checks/side_conditions.py:308-313`).

*What a pass gives:* each of the 18 numbers is ≤ its printed value. In particular K₀ ≤ 19.861 for K₀ = a/√c, the number before the division by 1 − K_N·ε (`final.py:537`, `:564-566`). By `final.py:520` a ≥ 1/√c. So 1/c ≤ K₀ ≤ 19.861 and c > 0.0503. With c ≤ c_low ≤ c_form (`final.py:231`) also c_form > 1/20. This is of use where a rounding amount is compared with c_form in the stages `weights` and `exterior`. It is not the only supplier: the clause `c_value` demands c = 3/50 exactly (`checks/clauses.py:341-349`), which is sharper, and the page of `weights/tail.py` uses that one. So no function needs this clause. The clause is called and demanded at the same lines as `check_sums_k8`.

## `check_weightDegrees_le` (lines 1715-1717)

The function returns true only if there is at least one weight spline and the degree d of every one is a whole number with 1 ≤ d ≤ 12. The splines are ε and μ of every piece and all functions ϑ_ab and ϖ_ab. The test is exact. A missing degree, a truth value, a number that is not whole, NaN and infinity count as 0 and give false (`integer`, 1693-1702). The other outputs are the number of splines and a record.

*Assumption:* these are all splines whose Bernstein products are formed. *Supplier: `weights/functions.py:84-99` checks and `weights/functions.py:113-114` collects the same four families from the same file.* Derivatives have a smaller degree.

*What a pass gives:* d ≤ 12. This limits the number of terms in the sums of `bernstein_hull` (`bounds/bernstein.py:217-237`), whose page cites this test, as does the page of `weights/functions.py` (`_check_spline`). The clause is called and demanded at the same lines as `check_sums_k8`.

## `check_pressureOrders` (lines 1738-1740)

The function goes through the scalars of all stored fields. A scalar with key (j₁, j₂) is a spline times t^(e₀) (1−t)^(e₁) x^(k_x) (1−x²)^(k_q) (`orbit/cell_grid.py:221`, `orbit/defect_program.py:253-261`). The function returns true only if at least one scalar "pressure" with j₁ + j₂ ≠ 0 exists and every such scalar has e₀ ≥ 1 and k_q ≥ 1. The other outputs are the number of these scalars and a record.

*Assumption:* the exponents are whole numbers. *Supplier: test `data/read.py:194-196`, made when the index of a field is read.* All fields are covered, since the names come from the same reader (1735).

*What a pass gives:* each part of a pressure with angular wave number ≠ 0 has the factors t and 1−x². So it vanishes at the origin and on the axis. Pressures with j₁ + j₂ = 0 are passed over (1725). The names of the fields (`data/read.py:786-799`) include the potentials; for a potential nobody tests the powers of such a pressure at the origin. By an argument by hand this does no harm (`Audit/data/read.md`, `potentials`, Why). The clause is a condition of the mathematics on the stored pressures. No function of the program reads the result. The test in the reader is weaker: `data/field_guards.py:38-41` counts for e₀ also zeros of the spline itself. The clause is called and demanded at the same lines as `check_sums_k8`.

## `check_modelDegrees` (lines 1790-1792)

For every cell of `cells.json` the function reads the shapes of all arrays in the file of the cell model, except the list of harmonics. The shapes come from the headers of the arrays. It returns true only if there is at least one cell, and for every cell:

- there is at least one array;
- every array is of the kind W, O, S or G (velocity, vorticity, strain, gradient of the vorticity) and has 3, 3, 9 or 9 components;
- the last two axes have the same length n ≥ 1, and n is the same for all arrays of the cell;
- the degree n − 1 is at most 100.

All comparisons are between whole numbers. The other outputs are the number of arrays and a record.

*Assumption:* these files are the ones that the cells read. *Supplier: the same folder and names in `data/read.py:946-956`.* That the entries are finite complex doubles, and that each harmonic has all four kinds, is not tested here but at `count/models_check.py:99-102` and `data/read.py:954`.

*What a pass gives:* every cell has at least one array, and all its arrays have one degree d ≤ 100, with the two axes of the degree last. `CellForm.__init__` and `lg_tables` in `cells/cell_form.py` rely on this: they read d from one array only (`cells/cell_form.py:1296`) and use it for all. The stage `cell_models` has its own test of d ≤ 100 (`models/cell_models.py:500`), made only if at least one harmonic is kept. The clause is called and demanded at the same lines as `check_sums_k8`.

## `spans_verdict` (lines 1868-1897)

*Notation.* B₀ < B₁ < … are the points of the mesh in t or in x. A spline of degree d has knots k₀ ≤ k₁ ≤ …. Its derivative of order r has the knots without the r first and the r last ones, and the degree d − r.

The function returns true only if there are ten splines and all of the following hold. The splines are ε and μ of the first piece with r ≤ 1, and ϑ_ab and ϖ_ab, a, b ∈ {0,1}, with r ≤ 2. Each is tested in t and in x.

1. d is a whole number ≥ 1 (1874).
2. For every cell let z be the rounded middle RN(RN(B_i + B_(i+1))/2), and ν the number of the last knot ≤ z (`spans_of`). Then k_ν ≤ B_i and B_(i+1) ≤ k_(ν+1). These are comparisons of doubles, so they are exact (`spans_hold`).
3. For every cell and each j = 0, …, d − r the exact weights of the Bernstein coefficient j are ≥ 0, have the sum 1, and are quotients p/q in lowest terms with |p|, q < 2¹⁰²² (`spans_weights`, 1836-1858). They are computed in fractions by `blossom` (`bounds/bernstein.py:128-138`).
4. In both meshes B_i ≤ z < B_(i+1) for every cell (`spans_scan`). So the meshes increase strictly, and the rounded middle is never the right end.

A NaN in a knot or a mesh point gives false or raises an error. If the denominator in `blossom` is 0, an error is raised, and the stage stops. The other outputs are the number of tested cells and a record.

*Assumptions.*
- The meshes and splines are those of the stage `weights`. *Caller: line 1902 with `spans_inputs` (1861-1865). It reads the same stored grids that `weights/tail.py:107` and `:117` use, and the same file of weights.*
- There is only one piece, and d ≥ 2 for ϑ_ab and ϖ_ab, so that d − 2 ≥ 0. *Test `weights/functions.py:73-75`; `:55-56` with `:98-99`.*
- The program chooses the same ν. *It uses the same formula on the same doubles (`bounds/bernstein.py:123`), and there it also tests d ≤ ν ≤ (number of knots) − d − 2 (`:124`).*
- The case x < 0 uses the same knots. *They are symmetric: test `weights/functions.py:57`. The coefficients are turned round, the mesh in x ≥ 0 stays (`weights/functions.py:122`).*

*What a pass gives,* as `bounds/bernstein.py` and `weights/functions.py` need it: each rounded middle lies in its cell and is not the right end; each cell lies in one knot interval, so the spline is one polynomial there; the exact weights are averages; and the quotient of two doubles at `bounds/bernstein.py:152` is formed from numbers below 2¹⁰²², so nothing overflows, and the quotient is 0 or above 2⁻¹⁰²². The knots (0,0,1,1) and (−1,−1,1,1) of `weights/tail.py:120` are not in the test. For them 2 is clear, since the meshes lie in [0,1].

The argument `weights` is given by no caller; then `spans_weights` is used. The clause is called through `check_weightSpans` (1900-1902) and demanded at the same lines as `check_sums_k8`.

## Other functions

| function | lines | what it is |
|---|---|---|
| `_stored` | 14-22 | glue: reads a stored result; a listed file that is not on the machine stops the stage |
| `holds_single` | 65-68 | glue: the only scalar with a given key and name, or none |
| `holds_names` | 71-73 | glue: names of the fields with a given beginning |
| `holds_modes` | 76-78 | glue: the list of modes of the hold splines |
| `holds_reference` | 81-87 | glue: the two spline spaces of one reference scalar |
| `holds_space_same` | 90-95 | part of `check_holdKeys`: equality of two spline spaces |
| `holds_used` | 98-110 | part of `check_holdKeys`: which stored keys are read for the modes |
| `holds_key_rows` | 113-145 | part of `check_holdKeys`: collects the scalars and counts coefficients ≠ 0 |
| `holds_keys_verdict` | 148-170 | part of `check_holdKeys`: the test itself |
| `holds_allowance_inputs` | 201-207 | glue: meshes and modes, kept for later calls |
| `holds_cell_maxima` | 210-215 | part of `holds_allowance_verdict`: exact maxima of t(1−t) and min(t, 1−t) on an interval |
| `check_holdSampleAllowance` | 283-286 | glue: calls `holds_allowance_verdict` |
| `holds_column_inputs` | 289-299 | glue: inputs of `holds_column_verdict` |
| `check_holdColumnAllowance` | 344-346 | glue: calls `holds_column_verdict` |
| `holds_levels_inputs` | 349-364 | part of `check_splineLevels`: builds the tree of squares again |
| `holds_levels_inputs.Levels._number_functions` | 357-358 | part of `holds_levels_inputs`: does nothing, so that the functions are not numbered |
| `holds_levels_verdict` | 367-374 | part of `check_splineLevels`: levels from 0 to 20 |
| `holds_root_step_verdict` | 385-393 | part of `check_splineLevels`: only recorded, decides nothing |
| `check_holdPieces` | 484-486 | glue: calls `holds_piece_verdict` |
| `_list` | 530-535 | part of `_pair`: a list, or none |
| `_double` | 538-539 | part of `_pair`: a double for the record |
| `_params_test` | 559-562 | part of `check_breaks_params` |
| `_defect_grids` | 569-579 | part of `check_breaks_passes`: reads the break points of the passes |
| `_grids_test` | 582-605 | part of `check_breaks_passes`: the test itself |
| `_couplings_test` | 613-621 | part of `check_couplings_normal` |
| `_a_omega_tables` | 628-632 | part of `check_a_omega_le`: reads the tables |
| `_a_omega_test` | 635-643 | part of `check_a_omega_le`: the test itself |
| `_projected_read` | 700-703 | part of `check_projected_conditions`: reads the units |
| `_projected_test` | 706-732 | part of `check_projected_conditions`: the test itself |
| `_member_shape` | 740-747 | glue: shape of a stored array from its header; used by `_exponent_scan` and `models_shapes` |
| `_exponent_test` | 807-816 | part of `check_exponent_sums` |
| `_node_gap` | 824-827 | part of `_prefactor_test`: a lower bound of 1 − cos(π/(2n)) in fractions |
| `check_prefactor_range` | 871-873 | glue: calls `_prefactor_test` |
| `_Lazy.__init__`, `_Lazy.__getattr__` | 882-883, 885-888 | glue: loads a module at its first use |
| `_load_adjoint`, `_load_read`, `_load_defect`, `_load_box` | 891-893, 896-898, 901-903, 906-908 | glue: the four modules loaded in this way |
| `_sum_columns` | 917-919 | glue: the numbers of the eight columns tested in `check_sums_k9` |
| `_ball_positive` | 963-966 | part of `_present`: middle + radius > 0, exactly |
| `_array_positive` | 969-972 | part of `check_sums_k3` |
| `_read_parts` | 975-983 | glue: reads all parts of the passes of the stage `defect` |
| `_parts` | 986-993 | glue: keeps these parts for later calls |
| `_joined` | 996-1008 | glue: joins the parts with the function of `orbit/box.py` and keeps the result |
| `_ring_sets` | 1011-1014 | glue: the inner rings and the rings beyond R_m |
| `_k1` | 1022-1046 | part of `check_sums_k1` |
| `_k2` | 1049-1081 | part of `check_sums_k2` |
| `_k3` | 1084-1094 | part of `check_sums_k3` |
| `_acting_rings` | 1097-1119 | part of `check_sums_k4`: the rings on which a field has a coefficient ≠ 0 |
| `_acting` | 1122-1129 | part of `check_sums_k4`: these rings for all adjoints and forces |
| `_k4_faults` | 1132-1152 | part of `check_sums_k4` |
| `_k5` | 1155-1159 | part of `check_sums_k5` |
| `_suprema_present` | 1162-1165 | part of `check_sums_k6` |
| `_cell_entries` | 1168-1174 | part of `check_sums_k6` |
| `_k6` | 1177-1189 | part of `check_sums_k6` |
| `_radii_positive` | 1192-1198 | part of `check_sums_k7` |
| `_k7` | 1201-1210 | part of `check_sums_k7` |
| `_summary_faults` | 1213-1252 | part of `check_sums_k8`: the test itself |
| `_ball_radii` | 1255-1261 | part of `check_sums_k8`: the radii in a nested list of balls |
| `_adjoint_columns` | 1264-1271 | part of `check_sums_k9`: item 1 |
| `_summary_lists` | 1274-1295 | part of `check_sums_k9`: the lists of item 3 |
| `_norms_grid` | 1298-1304 | part of `check_sums_k9`: number of cells of the grid |
| `_sums_of` | 1307-1310 | glue: the arrays of all units of a stage |
| `_context` | 1313-1318 | glue: the joined parts, k and the two sets of rings |
| `_counted`, `_counted.guarded` | 1416-1421, 1418-1420 | glue: a clause holds only if it also tested at least one object |
| `finite_decoded` | 1439-1445 | part of `check_geometryRecords`: hexadecimal texts to doubles |
| `finite_geometry_faults` | 1448-1459 | part of `check_geometryRecords`: the test of the records |
| `finite_geometry_records` | 1462-1468 | part of `check_geometryRecords`: reads the records |
| `finite_not_finite` | 1471-1490 | part of `check_geometryRecords`: finds infinity and NaN at any depth |
| `finite_level_faults` | 1493-1501 | part of `check_geometryRecords`: the test of the levels |
| `finite_level_summaries` | 1504-1507 | part of `check_geometryRecords`: reads the levels |
| `finite_factor_outside` | 1546-1551 | part of `check_divisionFactors`: the comparison with ±1000 |
| `finite_node_ends` | 1554-1558 | part of `check_divisionFactors`: the two end nodes of a cell; error in the section `finite_log2_bounds` |
| `finite_factor_items` | 1561-1583 | part of `check_divisionFactors`: reads exponents and mesh |
| `finite_tau_inputs` | 1631-1635 | glue: the table and the factors for `finite_tau_faults` |
| `check_tauNormal` | 1638-1647 | glue: calls `finite_tau_faults` |
| `_within` | 1658-1667 | part of `check_paperScalars_within`: all 18 present and within |
| `paper` | 1670-1674 | glue: calls the computation in `checks/side_conditions.py` |
| `_splines` | 1683-1690 | part of `check_weightDegrees_le`: the list of splines |
| `integer` | 1693-1702 | part of `check_weightDegrees_le`: a whole number, or 0 |
| `_degrees` | 1705-1712 | part of `check_weightDegrees_le`: the test itself |
| `pressure` | 1720-1730 | part of `check_pressureOrders`: the test itself |
| `_fields` | 1733-1735 | glue: the scalars of all fields |
| `models_shapes` | 1751-1759 | part of `check_modelDegrees`: reads the shapes |
| `models_verdict` | 1762-1787 | part of `check_modelDegrees`: the test itself |
| `spans_key` | 1799-1804 | glue: finds a function ϑ_ab in a table with one of three spellings of the key |
| `spans_splines` | 1807-1814 | glue: the ten splines of `spans_verdict` |
| `spans_of` | 1817-1819 | proposal: the knot interval of each cell; decided by `spans_hold` at 1883 |
| `spans_hold` | 1822-1827 | part of `spans_verdict`: item 2 |
| `spans_scan` | 1830-1833 | part of `spans_verdict`: item 4 |
| `spans_weights`, `spans_weights.q` | 1836-1858, 1842-1843 | part of `spans_verdict`: item 3, in exact fractions |
| `spans_inputs` | 1861-1865 | glue: splines and meshes for `spans_verdict` |
| `check_weightSpans` | 1900-1902 | glue: calls `spans_verdict` |
