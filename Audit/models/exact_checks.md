# models/exact_checks.py

Two tests with exact fractions, made once when the results of the stage `cell_models` are joined (`models/stage.py:254-256`). First: the tables of discs in the complex plane cover the ellipses and the segment [−1,1] on which the program bounds analytic functions. Second: the mesh of the second model Wˢ and the boxes of the cells are ordered, and their numbers are neither tiny nor huge.
What counts is that the tests pass. The numbers they return are only reported (`models/stage.py:257-260`); nobody reads them.

**Notation.** u = 2⁻⁵³. RN is rounding to the nearest double. "L1", "L7", "L10", "N8" are entries of `Common/Assumptions.md`, section 8. A line number without a file belongs to this file. For ρ > 1 put a = (ρ+1/ρ)/2 and b = (ρ−1/ρ)/2. The *ellipse* E_ρ is {x+iy : (x/a)²+(y/b)² ≤ 1}, with its inside. ι is the double nearest to 4·10⁻¹⁵; ι = 36.03u. A table is a list of centres c_k and raw radii r_k, all doubles. *The disc made from (c,r)* is the closed disc with centre c whose radius r′ is formed by `Disc.__init__` (`holds/covers.py:171-175`).

**No result.** A failed test raises an error (`arith/checks.py:8-11`). Python also stops when it is asked for the fraction of a number that is infinite or "not a number" (NaN), when it divides by 0, and at the smallest number of an empty list. Nothing in `models/` catches this, and the stage then has no summary (`driver/worker.py:393-409`). So below, "if the call returns" also means that all numbers read were finite.

## `semi_axes` (lines 56-59)

Exact. For a number ρ it returns the fractions a and b of the notation, where ρ is the exact value of the double. *Assumption:* ρ > 1, *caller* :103 and :152 with the constants 1.6, 2.2, 3.2, 5, 8, 14 of `holds/covers.py:274-285`. The callers use that a > b > 0 are the half axes of E_ρ for the same double ρ that the bounds use (`models/cell_models.py:402`, `holds/enclosures.py:450`). The tables are made with rounded half axes; the tests below compare them with the exact ones.

## `radius_lower_bound` (lines 62-71)

This function joins the exact tests to the discs that the card makes.

**Assumes.**
- r > 0 is a finite double, and x, y are the exact coordinates of a centre c. *Caller: :123 with the numbers of :104-106, and :136 with those of :135. The radii are > 0: contracts of `ellipse_fill` and `segment`, `holds/covers.py:302, 310`.*
- ι is the growth constant of the discs, and the constant that is added at the end is ≥ 0. *Test :186, on the two constants themselves.*
- `Disc.__init__` forms the radius from c and r by the formula under "Computes". *Caller: `models/cell_models.py:405-406` and `holds/enclosures.py:453` make the discs in this way, `holds/covers.py:172-175`; centres and radii go to the card unchanged (`holds/covers.py:338`).* The formula is not tested by the program; I compared the lines.
- Sums and products of doubles on the card are rounded once. *Specification.*
- The modulus of c that the card computes is ≥ (1−10u)|c|. *Specification: L1 gives 5u+4u²; source of PyTorch 2.9.1 with the CUDA table for `hypot`.*

**Concludes.** One output, a fraction L. Nothing is changed.
1. L ≤ r′, where r′ is the radius of the disc made from (c,r).
2. The same for the conjugate centre x−iy, because only |x| and |y| enter.
3. L > r. So r′ > r: the disc made from (c,r) contains the closed disc with the raw radius r. For this conclusion the accuracy of the modulus is not needed, only that the computed modulus is a number ≥ 0.

**Computes.**
- L = (r(1−2u) + ι·max(|x|,|y|)·(1−10u))·(1+ι)·(1−4u), without rounding.
- On the card: r′ = RN(RN(RN(r + RN(ι·m′))·RN(1+ι)) + RN(10⁻¹⁴⁰)), with m′ the computed modulus of c.

**Why.** Nothing here is small: r ≥ 0.12 in the tables of `check_filling` and `check_segment`, r ≥ 0.06 in those of `check_boundary` (for conclusion 3), and 0.1 < |c| < 8 in all tables. Adding 10⁻¹⁴⁰ and rounding does not go below the product before it. In r′ the part from r has lost at most (1−u)³ ≥ 1−3u: the sum, RN(1+ι), the product. L allows (1−2u)(1−4u), which is smaller. The part from the centre has lost one factor 1−u more and the error of the modulus, together at least (1−10u)(1−u)⁴ ≥ (1−10u)(1−4u); and max(|x|,|y|) ≤ |c|. This gives 1 and 2. For 3: (1−2u)(1−4u)(1+36u) > 1, and in r′ even (1−3u)(1+36u) > 1. ∎

**Used by.** `check_filling` (:123), `check_segment` (:136); conclusion 3 also by `check_boundary`.

**Open.** Nothing.

## `CornerMargin.inside` (lines 80-87)

Exact. The answer is "true" if and only if (p₁−c₁)²+(p₂−c₂)² ≤ L², decided with fractions. *Assumption:* L > 0, *caller* :126, :139, :140 with L from `radius_lower_bound`. So "true" means: the point p lies in the closed disc with centre c and radius L. The callers use only this. As a side effect the function keeps in `value` the smallest number 1 − |p−c|²/L² seen so far, rounded to a double. This number is only reported and decides nothing.

## `check_filling` (lines 96-128)

**Assumes.**
- (ρ,n_x,n_y) is (ρ,10,5) for one of the six ρ, or (2.2,6,3). *Caller: :191 with the constants `holds/covers.py:274-286`.*
- All radii of the table are equal, because only the first one is read (:123). *Contract of `ellipse_fill`: it fills one number into the whole list, `holds/covers.py:305`.*
- The contract of `radius_lower_bound`.

Nothing is assumed about the accuracy of the table. If it were wrong, the test would fail.

**Concludes.** No returned value. The number kept in `margin` can become smaller. If the call returns:
1. The discs made from the table cover the closed upper half of the filled ellipse, {x+iy ∈ E_ρ : y ≥ 0}.
2. The discs made from the table and from its conjugate centres, with the same radii, cover all of E_ρ. This is what the program uses for (2.2,6,3): `holds/covers.py:332-333`.

**Computes.** The table is formed by the program's own function (:102). All further steps are exact.
1. x₁ < … < x_(n_x) and y₁ < … < y_(n_y) are the different coordinates of the centres. Test: there are n_x and n_y of them, y₁ > 0, and no centre occurs twice.
2. The cuts in x are −a, the midpoints of neighbours, a. The cuts in y are 0, the midpoints, b. Test: both lists are ordered.
3. This gives n_x·n_y closed rectangles, one for each pair (x_i,y_j).
4. If (x_i,y_j) is a centre: test that the four corners lie in the disc with radius L.
5. If not: let p be the smallest |x| in the rectangle and q its smallest y. Test: (p/a)²+(q/b)² > 1.

**Why.** By the ordered cuts the rectangles fill [−a,a]×[0,b], which contains the upper half of E_ρ. In case 4 the rectangle lies in the disc, since a disc is convex, and L ≤ r′. In case 5 each point has |x| ≥ p and y ≥ q ≥ 0, so it lies outside E_ρ. For the conjugate centres use conclusion 2 of `radius_lower_bound`. ∎

*A test on the edge.* For the tables (ρ,10,5) the corner (0.6a, 0.8b) of a dropped rectangle lies exactly on the ellipse, because 0.6²+0.8² = 1. The rounded centres move this corner by a few u. So the last digits decide whether the program drops this rectangle, and whether the test in step 5 then passes. In a separate calculation it passes for all six ρ, for four of them by less than 10⁻¹⁶. If it failed, there would be no result; a false conclusion cannot arise.

**Used by.** `check_disc_tables` (:191).

**Open.** Nothing.

## `check_segment` (lines 131-142)

Exact, with the contract of `radius_lower_bound` for each entry. The table is that of `segment(n)` (`holds/covers.py:308-310`). For k = 0, …, n−1 the test asks that the centre c_k is real and that both points 2k/n−1 and (2k+2)/n−1 lie in the disc around c_k with radius L_k. If the call returns, the discs made from the table cover [−1,1]: the n intervals between these points fill [−1,1], and a disc contains the interval between two of its points. *Assumption:* n ≥ 1, *caller* :195 with n = 4 and n = 8 (`holds/covers.py:277-278, 285`). It returns nothing; the number kept in `margin` can become smaller. Nothing is assumed about the accuracy of the table.

## `check_boundary` (lines 145-163)

Its parts are `arctan_inverse`, the constant `PI` (:40) and `cos_sin`.

**Assumes.**
- (ρ,n) is (ρ,28) for one of the six ρ, or (2.2,24). *Caller: :193, :197 with the constants `holds/covers.py:274-286`.* What the argument needs is 16 ≤ n ≤ 8000. The lower limit is tested at :154. The upper limit is **not** tested, see below.
- For the last sentence of the conclusion only: conclusion 3 of `radius_lower_bound`.

**Concludes.** No returned value, nothing is changed. If the call returns, then for each θ in [0,π] there is a k with |a·cos θ + i·b·sin θ − c_k| ≤ r_k. So the closed discs with the *raw* radii r_k cover the upper arc of the boundary of E_ρ. By conclusion 3 of `radius_lower_bound` the discs made from the table cover it too.

*Room.* For n = 24 and n = 28 this stays true if each centre and each radius of the table is changed by up to 3·10⁻⁶·a.

*What the test at :155 does not give.* It asks for h²/25 > 3·10⁻¹³ with h = π/(2n). The argument needs h³/25 > 1.1·10⁻¹³. For n = 12000 the test passes, but h³/25 is 0.9·10⁻¹³: a radius a·h(1−10⁻¹³) and a centre that is wrong by a·10⁻¹³ would pass and could leave a gap. No call has such an n. The right inequality is tested for the same tables at `checks/side_conditions.py:151, 587`.

**Computes.** All steps are exact, but π, cos and sin are replaced by fractions.
- π̃ = 16·A₆₀(5) − 4·A₂₀(239), where A_m(k) is the sum of the first m terms of the series of arctan(1/k). h̃ = π̃/(2n).
- For each k: C and S are the sums of the Taylor series of cos and sin at t = (2k+1)h̃ up to the power t⁵⁹.
- Tests: the table has n centres; h̃ < 1/10; h̃²/25 > 3·10⁻¹³; |c_k − (aC+ibS)| ≤ 10⁻¹³·a, as an inequality of squares; r_k ≥ a·h̃·(1−10⁻¹³).

**Why.**
1. Machin's formula π = 16 arctan(1/5) − 4 arctan(1/239) and the rule for alternating series give |π̃−π| < 10⁻⁸⁴. For 0 < t < 3.2 the Taylor sums err by at most 3.2⁶⁰/60! < 10⁻⁵⁰. So c_k is at most a(10⁻¹³+10⁻⁴⁹) from the exact point z_k of the arc with angle θ_k = (2k+1)h.
2. Each θ in [0,π] has |θ−θ_k| ≤ h for some k. The distance of the two points of the arc is 2|sin((θ−θ_k)/2)|·√(a²sin²m+b²cos²m) with m the mean of both angles, so at most 2a·sin(h/2) ≤ a(h−h³/24+h⁵/1920) ≤ a(h−h³/25), because h < 1/10.
3. So the distance to c_k is ≤ r_k if h³/25 ≥ 10⁻¹³(1+h) + 10⁻⁴⁸. For n ≤ 8000 the left side is > 3·10⁻¹³. For n = 28 it is 7.06·10⁻⁶, for n = 24 it is 1.12·10⁻⁵; this is the room. ∎

**Used by.** `check_disc_tables` (:193, :197).

**Open.** Nothing.

## `check_full` (lines 166-175)

Exact comparisons of doubles. The first table is that of `ellipse_full(ρ,n)`, the second that of `ellipse_boundary(ρ,n)` with k entries (`holds/covers.py:289-316`). If the call returns, the first table has 2k centres; the first k are those of the second table, the others are their conjugates in the same order, and all radii agree. "Not a number" would fail. *Assumption:* the same (ρ,n) has passed `check_boundary`, *caller* :197-198. Together: the discs of the first table cover the whole boundary of E_ρ, because the lower arc is the mirror image of the upper one. It is called for (2.2,24) only and returns nothing.

## `check_disc_tables` (lines 178-201)

**Assumes.**
- The list `GRID_TABLE` names each table that the program uses for its bounds. *Caller: all tables are made in `grids`, `holds/covers.py:328-335`, from the constants that also form the list (`holds/covers.py:274-286`); ρ comes only from the list of six (`models/cell_models.py:402-404`, `holds/enclosures.py:450-452`).*
- The tables used are the tables tested here. The test runs once, in the process that joins the results; the units of the stages `cell_models` and `holds` form the tables again. *Specification: the same function with the same constants gives the same number of discs (N8). Sums, products, quotients and roots of doubles have one possible result. That the program is the same: test `driver/worker.py:365-366`.* `math.hypot` gives the same bits with the same Python program (*L10; source of Python 3.13*). For cos and sin of NumPy another process could in principle give other last digits. *Specification for their error: L7 (≤ 5u); source of NumPy 2.5.5 and manual of the GNU C library.* An error of some last digits would do no harm: the room is 3·10⁻⁶·a for the arcs, and about 10⁻¹²·r, that is 9000u·r, for the other tables (own calculation: the smallest margin of a corner is 2.01·10⁻¹² in the squares).
- The contracts of the four tests above.

**Concludes.** One returned value: the smallest number that `CornerMargin.inside` has kept, a double. It is reported as `disc_margin` (`models/stage.py:259`), and nobody reads it. If the call returns, then for the discs made from the tables:
1. For each of the six ρ the table (ρ,10,5) covers {z ∈ E_ρ : Im z ≥ 0}.
2. For each of the six ρ the table (ρ,28) covers the upper arc of the boundary of E_ρ.
3. The tables with n = 4 and n = 8 cover [−1,1].
4. The table (2.2,6,3) with its conjugates covers all of E_2.2, and the table (2.2,24) with its conjugates covers its whole boundary.

*What the callers use.* A pair of tables from `grids` covers the product of the two sets. So a function of two variables that is bounded on each product of discs is bounded on E_ρ⁺×[−1,1] (or on E_ρ⁺×E_2.2 for pieces at the origin), and its values on the boundary are bounded by the discs of the arcs. Only upper halves E_ρ⁺ are covered in the first variable. That this is enough, by the symmetry z → z̄, is for the user to show (pages `holds/covers.md`, section `grids`, and `models/cell_models.md`, section `_primitive_bounds`).

**Computes.** A test of the two constants (:186), then one or two tests for each entry of the list. An entry of an unknown kind stops the call (:200).

**Why.** Collects the conclusions of `check_filling`, `check_boundary`, `check_segment`, `check_full`. ∎

**Used by.** `models/stage.py:254`, once in each joining of the stage. The conclusion is used for `_primitive_bounds` (`models/cell_models.py:403-443`) and for `HoldErrors._bounds` (`holds/enclosures.py:451-482`). The stage `holds` runs before this test; its numbers count only because the final step asks that both stages passed (`final.py:155-162`).

**Open.** Nothing.

## `check_geometry` (lines 210-244)

**Assumes.**
- The arguments are the numbers with which the cell models were computed. *Caller: `models/stage.py:255-256`, the only one. L₀, r_c, β_c and the two meshes come from `_state`, which the units call too (`models/stage.py:110, 187`); it reads the same stored file, whose checksum is compared (`driver/store.py:178-192`). The boxes are those of all cells of the data (`models/stage.py:112, 124, 182`).*
- Each box has four numbers, and there is at least one box. *Another number of entries stops with an error. Test `models/stage.py:203`.*

**Concludes.** Two outputs, pairs of fractions: the smallest and the largest nonzero modulus among the numbers of the mesh, and the same for the boxes. They are only reported. If the call returns, then with t_i, x_j the exact values of the mesh points:
1. 0 = t₀ < t₁ < … < 1 and 0 = x₀ < x₁ < … < 1, and both meshes end at 1.
2. All widths t_(i+1)−t_i and x_(j+1)−x_j, all inner t, 1−t, x, 1−x, and all inner radii |L₀|·t/(1−t) lie in [10⁻¹²,10¹²]; the last statement holds if L₀ ≠ 0.
3. Each box (r₁,r₂,z₁,z₂) has 0 ≤ r₁ < r₂ and 0 ≤ z₁ < z₂. The numbers r₂, z₂ and the sides r₂−r₁, z₂−z₁ lie in [10⁻¹²,10¹²], and r₁, z₁ are 0 or lie there.
4. Each of |L₀|, |r_c|, |β_c| is 0 or lies in [10⁻¹²,10¹²].

*What it does not give.*
- That L₀, r_c, β_c are > 0, or not 0: a zero is passed over and a sign is lost (:206). *Another data check does this: `defect/ranges.py:74-76` for the field of Wˢ, called at `defect/ranges.py:302` (page `defect/ranges.md`, `field_data_size`, 2).*
- Anything about the mesh of the hold fields. It is another mesh; `holds/covers.py:78` tests its knots.
- Anything about rounded numbers. The program uses RN(1−t) and rounded widths; the exact ones are tested here.

**Computes.** Differences, products and quotients of fractions, comparisons with 0, 1, 10⁻¹² and 10¹². The part `nonzero_modulus_range` takes the smallest and the largest modulus of the numbers ≠ 0.

**Why.** Read off the tests. For 2: 1−t is not 0 for an inner point (tested first, :221-224). A number > 0 is not passed over, so it is in the range. ∎

**Used by.** `models/stage.py:255`. The conclusion is used in `models/cell_models.py`: widths and knots in `StatePolynomials.__init__`, boxes in `orthonormal_legendre` and `_primitive_bounds`. Conclusion 3 is also used by `pieces` (`holds/covers.py:70-125`), which tests only moduli.

**Open.** Nothing.

## Other functions

| function | lines | what it is |
|---|---|---|
| `arctan_inverse` | 31-36 | part of `check_boundary`: the sum of the first terms of the series of arctan(1/k), exact |
| `cos_sin` | 43-53 | part of `check_boundary`: 60 terms of the Taylor series of cos and sin together, exact |
| `CornerMargin.__init__` | 77-78 | glue: no margin seen yet |
| `midpoint_cuts` | 90-93 | part of `check_filling`: first end, midpoints of neighbours, last end |
| `nonzero_modulus_range` | 204-207 | part of `check_geometry`: smallest and largest modulus of the numbers that are not 0; zeros are left out without a word |
