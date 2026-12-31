# The lengths of the rows in the pairings

`add_pairing` (`orbit/box.py:540-557`) forms scalar products of long rows of numbers.
Squares below 2⁻¹⁰²² lose digits on the card. So a computed length can be too small by about 10⁻¹⁵⁷, and a radius by this times the length of the other row.
This page bounds the lengths and the error lengths of all rows in the five tables of pairings with test fields. The result: they are at most 10⁹⁶, proved in Lean (`Common.Lengths.rows`); 10⁹⁸ is needed. This is enough for the radii to pay the whole loss. The bounds hold in a run that ended with PASS (section 2).
`LIMITS.md`, section 5, says in short what is done by hand.
**State.** All eight theorems of this page are proved in Lean (folder `Common/Lengths/`); each section says under **In Lean** what they state and assume. The last two are `rows` and `lengths_suffice` (`Suffice.lean`). By hand stay: that each row of the program is one of the rows of the Lean statement (section 5), the degrees of the test weights (section 2), and what the data tests give for them. The numbers of Lean are cruder than a sharper estimate by hand, which gives 6·10⁹²; a second reader and two small programs confirmed that one. It is kept in section 5 as a remark. The proof rests on library facts that other pages carry too (`Assumptions.md`, section 8, L3, L4 and L5); L4 is needed only in a much weaker form (section 6).

Words as in `Words.md`. Line numbers ":n" without a file belong to `orbit/box.py`. s = 1−t.

## 1. Which numbers need a bound, and why this is enough

*The five tables.* "centre_tests" (:1078), "tangent_tests" (:484), "second_order_tests" (:801), "linear_tests" (:867) and "kappa_tests" (:869). Two other call sites do not matter here: :769 never runs, and for the table "gram" (:489) the limit 10¹⁰⁰ from `defect/ranges.py:151-158` is enough (page `orbit/box.md`, `cell_tangent`).

*Where.* These tables are formed only on cells of class 0, that is where the cut-off χ is 0 (:265, 658, 812, 1009). So χ and its derivatives do not occur.

*What is needed.* This is shown on the page `orbit/box.md`, `add_pairing`, Why, 1 to 5:
- A row is *tiny* if its error length plus 1.01·n·u times its length is below 2·10⁻¹⁴⁹ and the row is not exactly 0. If neither row of a call is tiny, the radius pays the loss in the same call, however long the rows are.
- If one row is tiny, the call loses at most 3.1·10⁻¹⁵⁷·L. Here L is the larger of the length and the error length of the *other* row.
- One entry of a table gets fewer than 1.84·10¹¹ calls. At least 5·10⁻³⁷ of its final radius is to spare.

So, with these numbers, the radii pay the whole loss if L ≤ 8.7·10¹⁰⁸ in all calls with a tiny row, since 3.1·10⁻¹⁵⁷·1.84·10¹¹·8.7·10¹⁰⁸ < 5·10⁻³⁷. The other pages ask for L ≤ 10⁹⁸, and only this is used. This page shows L ≤ 10⁹⁶, for every row, tiny or not.

*Tiny rows cannot be excluded.* This would have been the other way. It fails:
- Coefficients are tested only from above (`defect/ranges.py:86-92`). One coefficient 10⁻²⁰⁰ passes, and it can be the only one of an adjoint field on a cell.
- Even without such a coefficient tiny rows are to be expected. Suppose that on a cell one adjoint field has coefficients and another has none. Both are computed in one batch (`orbit/defect_program.py:329-352, 363-392`). The second one gets middles 0 and radii of about 2⁻¹⁰⁰⁰ (page `arith/balls.md`, `band_apply`, conclusion 4). The squares of these radii are 0 on the card. So the row is tiny and not exactly 0.
- The range monitor does not run in this stage.

**In Lean.** `Common.Lengths.radii_pay` is the arithmetic above and nothing more: it assumes the number of calls, the amount to spare and the loss of one call in the four cases (neither row tiny, one, the other, both), as `orbit/box.md` gives them by hand. The chain to the result does not use it. It uses `add_pairing.contract` and `add_pairing.loss`, whose constants are larger (7·10⁻¹⁵⁷·L for one call). There the radii pay up to about 2·10¹⁰⁸, not 8.7·10¹⁰⁸; for L = 10⁹⁸ all calls together lose less than 1.3·10⁻⁴⁷.

## 2. What the program tests

The fields are the state, the tangents, the forces and the adjoints. The tests in `defect/ranges.py` and `checks/side_conditions.py` run after the stage defect. `final.py` reads the stage `ranges` (`final.py:117`), but not `side_conditions`, which comes after `final` (`driver/stages.py`). Row k stands there. So the bounds of this page hold in a run that ended with PASS, and not from the result of `final` alone. There is no circle: these tests read the data and the parameters, not the pairings. They read the files again. For row k no line compares these files with those of the earlier stages (`Audit/Common/Assumptions.md`, section 8, N27).

| | size | supplier |
|---|---|---|
| a | 3 ≤ m ≤ 20, 0 < β ≤ 40, 10 ≤ L₀ ≤ 100, 10 ≤ r_c ≤ 200 | *data check* `defect/ranges.py:74-76` |
| b | keys with \|j₁\|, \|j₂\| ≤ 100. So \|w\| ≤ 200, \|k\| ≤ 4000, and a sum over keys has at most 201² = 40401 terms | *data check* `defect/ranges.py:80` |
| c | real and imaginary part of each coefficient ≤ 5·10⁵ | *data check* `defect/ranges.py:92` |
| d | polynomials of degree p+nl−2 ≤ 48; half width of a cell of the mesh ≤ 10 × the scale at each end | *data check* `defect/ranges.py:51-53` |
| e | nl is 0, 1, 2 or 3 | *test* `data/read.py:148`, for each mesh in t and in x (:156, 165 there) |
| f | mesh in t, cell [a, b], half width H: min(b(1−a), 1/4) ≤ 200H. Mesh in x: H ≥ 2·10⁻⁴ | *data check* `defect/ranges.py:56-61` |
| g | powers of x and q are 0, 1 or 2; exponents of t and s are 0 to 4 | *data check* `defect/ranges.py:86`, *test* `data/read.py:385, 433` |
| h | exponent of s: ≥ 1, and ≥ 2 for omega and the pressure; one more for the forces, two more for the adjoints. u_r and u_theta contain q², the pressure q if k ≠ 0 | *test* `data/read.py:426-439`; the 0, 1, 2 for the kind of field: `defect/defect.py:350-353` |
| i | forces and adjoints have no pressure | *test* `defect/defect.py:346-347` |
| j | common mesh: first inner break in t ≥ 10⁻³, last one ≤ 1−10⁻⁵, last one in x ≤ 1−4·10⁻⁴ | *data check* `defect/ranges.py:170-171` |
| k | the first inner knot of χ is a break of the common mesh, and no inner knot is larger than the last inner break | *later test* `checks/side_conditions.py:632-637` (`cutoffKnots`); a clause that fails stops the run at :704 there |
| l | \|λ̄\| ≤ 10, at most 100 forces, \|d_a\| ≤ 1, so \|dβ\| = 2m\|d_a\| ≤ 40 | *data check* `defect/ranges.py:163-166`; `defect/defect.py:396`. Line 166 counts the radii; that there are k of them, one for each force: *test* `data/read.py:1159` |
| m | at most 144 nodes in t and 128 in x on a cell of class 0 | page `orbit/box.md`, `add_pairing`, "Number of calls". The second calculation of some cells (:930-953) takes 3 more; its tables are only compared and then thrown away, so they need no bound |
| n | a row has n < 2·10⁸ entries | *test* :546 |
| o | the results are finite, so every radius on the way is finite | *test* :1189 |
| p | **no report in the fault word**: the matrix products of `torus_samples` and of `add_pairing` had rows in the range of their kernels. Without this the computed norms and rests have no upper bound (section 3) | *test* `orbit/torus.py:145` and :1187 (`raise_if_fault`), before the results are used; one stream, so no bit is lost (`orbit/box.md`, common suppliers) |

*The cells of the grid.* A cell of class 0 is never the last one in t. For there is a cut-off (*test* `defect/defect.py:398`; it is demanded because k ≥ 1, *test* `data/read.py:769`), and then the last cell has class 1 (*test* `orbit/cell_grid.py:126-131`). From this, j, k and the page `orbit/polynomials.md` (`refine_breaks`, conclusions 1 and 2): a cell (a, b) of class 0 has b ≤ 1−10⁻⁵, and the first break after 0 is ≥ 10⁻³. In one cell s changes at most by the factor 1.51, because the program divides each old cell but the last in steps of at most 1.5 (page there, Computes and Why, 4). So b−a ≤ 0.51·s for each s of the cell, and the half width of the cell is ≤ 0.17.

*How much of row k is needed.* Little. No bound of section 5 grows when s becomes small, so s ≥ 2⁻⁵³ would do in place of 10⁻⁵; this holds for all doubles below 1. Of the first inner knot only a lower limit is needed. With 10⁻¹⁵ in place of 10⁻³ the lengths stay below 10¹⁰⁵, and the radii still pay.

*The nodes.* The largest Gauss node ξ on (0,1) for N nodes has 1−ξ ≥ 1/(2N+1)² (page `defect/ranges.md`, `factor_sizes`, Why, *q*, for N ≤ 100; it was calculated for all N ≤ 144, and there is a factor 4.5 to spare). With j and m this gives at every node:
- 1/q ≤ 257²/(4·10⁻⁴) < 1.66·10⁸;
- t ≥ 10⁻³/289², so 1/R = s/(L₀t) ≤ 8.4·10⁶·s;
- R ≤ 100/s, and 1/s ≤ 10⁵.

**The number of signatures of one batch with the same name.** No data check limits it; the old estimate took 100 for the scalars of one key. Call it S. For each name and key the program sums over *all* signatures of the batch with that name, also over those that have no scalar with the key; their coefficients are 0 (`orbit/defect_program.py`, `evaluate_batch`). On one cell the scalars with one key and name have different signatures, because a family holds a key only once (*test* `data/read.py:277`), so there are at most S of them. Two suppliers:
1. *Specification: CUDA.* All signatures of a batch go into one compiled kernel (`orbit/defect_program.py:227, 405`). Each needs at least one array of values. The block of arguments has 48 bytes for each array: three addresses and three steps (`arith/balls.py:599-613`). It is handed to the kernel by value. The CUDA Programming Guide limits the arguments of a kernel to 32,764 bytes in all; before version 12.1 it was 4 KB. So **S ≤ 682**. (Guide, chapter "C++ Language Support", 5.3.10.5.4, on the parameters of `__global__` functions. For the older limit, which still holds for cards before Volta: an article of NVIDIA on version 12.1. Both looked up on 29 December 2026 through a reading tool.)
2. *Memory.* All values of the signatures of a batch lie on the card at the same time (`orbit/defect_program.py:367-392, 405`). One signature has at least 4 nodes with 40 bytes each. So a card with less than 2⁴⁰ bytes gives S < 6.9·10⁹. This alone is already enough; see the end of section 5.

**The errors of the interpolated weights.** No line limits them from above; the old estimate took (1+e_t)(1+e_x) ≤ 1001. The program computes them from a theorem on interpolation, and this gives a bound for every possible cell: **e_x = 0 and e_t ≤ 7.2·10¹⁰.**
- *Which factors are interpolated.* Take the degree tuples of the page `orbit/defect_program.md` (Notation, and the table under `slot_degrees`). With h one finds by hand, for every product of a row with a component of ζ: p_t ≥ −2, p_s ≥ 1+3, p_y ≥ 0, p_v ≥ 0, and p_d ≤ 3+1. By `orbit/cell_grid.py:263-268` only the factor d(t)^{−p_d} remains, d = L₀²t²+r_c²s². In x nothing is interpolated, and the error is the exact 0 (`orbit/tables.py:297-298`).
- *The bound.* Let ℓ ≤ 0.17 be the half width of the cell and n ≥ 8 the degree. The program takes the least of several bounds (`orbit/tables.py:198-208`). The one for the first ellipse, ρ = 1.2, gives e_t ≤ 4/(1.2⁸·0.2)·Q⁴ = 4.66·Q⁴. Here d(t) = (L₀²+r_c²)·|t−π|² with the complex zero π, and Q is the largest |t−π|² on the cell, divided by g². The number g is the distance of π from the rectangle around the ellipse, whose half sides are 1.017ℓ and 0.184ℓ.
- *Q ≤ 352.* With c = r_c/L₀, 0.1 ≤ c ≤ 20, one has Im π = c/(1+c²) ≥ 20/401 > 0.0498, and 20/401 ≥ 0.293·0.17 ≥ 0.293ℓ. Let y ≥ 0 be the horizontal distance of π from the rectangle and e = Im π − 0.184ℓ ≥ 0.109ℓ. Then g² = y²+e², and |t−π|² ≤ (y+2.017ℓ)² + (Im π)² on the cell. By Cauchy and Schwarz (y+2.017ℓ)² ≤ (y²+e²)(1+(2.017ℓ/e)²). And Im π/e ≤ 0.293/0.109. Together Q ≤ 1+342.5+7.3 < 352, so e_t ≤ 4.66·352⁴ < 7.2·10¹⁰. Below 10¹¹ is used.

The limit 1001 of the old estimate is not needed, and the tests of section 2 do not give it. For the first cell (0, 1/3), L₀ = 100, r_c = 10, p_d = 4 and n = 8 the formula of the program gives e_t ≈ 1.7·10⁶ (calculated with doubles). The one state file that was looked at has a much finer mesh (widest cell 0.036, page `orbit/polynomials.md`, `refine_breaks`); the e_t of a run is not known here. On a net of cells and values c the largest number was 2.3·10⁶ (cell (0.019, 0.351), c = 0.1).

**In Lean.** `Common.Lengths.nodes` gives the bounds of the two paragraphs on the cells and the nodes: for a cell of class 0, b ≤ 1−10⁻⁵, the half width is ≤ 0.17 and b−a ≤ 0.51·s; at every node t ≥ 10⁻³/289², s ≥ 10⁻⁵, 1/R ≤ 8.4·10⁶·s, R ≤ 100/s, 0 ≤ x < 1 and 1/q ≤ 1.66·10⁸. It assumes the data tests j and k, the class of the last cell, what `orbit/polynomials.md` says about `refine_breaks` (that function has no Lean), at most 144 and 128 nodes of Gauss, and 10 ≤ L₀ ≤ 100. The two meshes of the fields in its statement are the common mesh. The tests are made in doubles and are taken as exact. `Common.Lengths.interpolated_weights` gives e_x = 0 and e_t ≤ 7.2·10¹⁰ for every such cell and every degree n ≥ 8. It also assumes 10 ≤ r_c ≤ 200 and, **as a hypothesis**, the degree bounds p_t ≥ −2, p_s ≥ 4, p_y ≥ 0, p_v ≥ 0, p_d ≤ 4, which this page finds by hand. It speaks of the runs in which the upper ends that Arb gives are near the exact numbers (L3, L4). It bounds e_t and e_x one by one, not the combined error that `CellGrid.weights` returns. The bound for S is part of `values_of_one_key` (section 4).

## 3. How sizes grow in ball arithmetic

For a ball let its **size** be B = |h|+|l|+r; for a complex ball |h₁|+|h₂|+|l₁|+|l₂|+r. The size bounds the middle *and* the radius. So one estimate gives lengths and error lengths together. Each operation gives, by its formula for the radius (page `arith/kernels/balls.md`):
- sum: B ≤ (1+2⁻⁴⁰)(B(a)+B(b)) + 2⁻⁹⁹⁰; product: B ≤ (1+2⁻⁴⁰)·B(a)B(b) + 2⁻⁹⁹⁰·(1+B(a)+B(b)); product with a number f: B ≤ (1+2⁻⁴⁰)·|f|·B(a) + 2⁻⁹⁹⁰; sign, conjugate, real and imaginary part, factor i: no growth. The absolute terms are needed for very small numbers. Without them a sum is false for a = 2⁻¹⁰⁷⁴, b = 0 (`sum_page_bound_false`), and a product with the term 2⁻⁹⁹⁹ alone is false for a = 2³³², b = 2⁻¹⁰⁷⁴ (`product_page_bound_false`);
- 1/x: B ≤ 3.1/|x| if the radius is finite. For the radius is 2|h′|E with E < 1/2, or it is infinite, and then o stops the pass;
- a sum of products: a short product has B ≤ (1+2⁻³⁰)·ΣA_kC_k + 2⁻⁹⁹⁰·(1+ΣA_k+ΣC_k), with A_k, C_k the sizes of the factors; `band_apply` has B ≤ (1+2⁻³⁰)·(ΣT_kB_k + ((1+2⁻⁴⁰)·eta + 2⁻¹⁰⁷⁴)·ΣB_k) + 2⁻⁹⁹⁰, with T_k the sizes of the table entries and B_k those of the coefficients. The number eta is the largest part of a radius in the whole table that is not covered by 2⁻¹⁰⁴ times the value (`orbit/cell_grid.py:190-193`);
- the sum over the keys at one pair of angles (`torus_samples`): at most **G = 4·10⁶** times the largest size A of an amplitude, plus 2⁻²⁵⁰·(1+A). It uses *upper* bounds for what the matrix product computes; `arith/residue_product.md` states only lower ones, so they are proved here (next paragraph). *Why:* `ball_product` gives a size of at most 30·‖α‖‖β‖, with α the row of sizes of the amplitudes and β that of the roots of unity. (Its radius has two products; each factor is at most 4.4 times and 2.1 times such a norm; the rest from rounding to integers is at most the number itself.) With K keys ‖α‖ ≤ √K·max and ‖β‖ ≤ 3√K. So the factor is 90K ≤ 90·40401.

**Upper bounds in the matrix product.** Let N be the exact Euclidean norm of a row of size words, one word |h|+|l| for each real number, with at most 80802 numbers of size at most 2⁴⁰⁰. In a run *without a report* (p):
- the computed norm of the row is at most 1.001·N + 2⁻³⁰⁰. *Why:* it is the rounded root of a sum of squares that is rounded upwards. At most 2¹⁷+20 roundings lie above one square, each raises the sum at most by the factor 1+2u, and all together lose less than the factor 1+10⁻⁶. Squares near 0 add less than 2⁻⁶⁴⁰ in all;
- the computed rest of the rounding to integers is at most 2.1·N + 2⁻³⁰⁰. *Why:* the integer nearest to q is not farther from q than 0 is, so the rest of one number is at most its scaled size 2^s·|x|; numbers with |q| < 2⁻⁴⁰⁰ get the rest 2⁻⁴⁰⁰. So the root of the sum of the squares is at most (1+10⁻⁷)·2^s·N + 2⁻³⁵⁹, and the program multiplies it by 2^(−s), rounded upwards. The second part stays small because 2^(−s) ≤ 2⁻²⁰·(computed norm) + 2⁻²⁴: this is how the norm kernel chooses s. It needs that s comes from that kernel (the program gives no exponents, `arith/residue_product.py:368-412`) and that |s| ≤ 480, which "no report" says;
- the computed norm of the radii is at most 1.001 times the exact one + 2⁻³⁰⁰, for finite radii of at most 2⁴⁰⁰.

*The radii of the torus matrix are at most 1/100.* The roots of unity are made by `arb_to_ball` (`orbit/tables.py:66-72`): the high word is the double nearest to the midpoint and the low word the double nearest to the rest (L3), and the Arb radius is at most 10⁻²⁰ (L4). So the low word is small and the radius of a root is at most 10⁻⁸. The entry conj(a·c)·m has two products and m ∈ {1, 2}; its radius is then far below 1/100. It is not enough that some two words with a radius that pays for them come out: with the words 0 and 1 for the root 1 the low word would not be small and the argument would fail.

The absolute terms stay far below 1 in all that follows. The factors 1+2⁻⁴⁰ and 1+2⁻³⁰ give together less than 1.01. A formula with signs is bounded by the same formula with + everywhere.

**In Lean.** `Common.Lengths.ball_sizes` states the rules of this section for the Lean operations with their roundings, with the absolute terms as above, and also for `ball_widen` and a whole formula. It assumes that factors are at most 2⁴⁰⁰ and sums at most 2⁹⁰⁰; for 1/x that the radius of the result is finite, and then B ≤ 3.1/|x| with x the number that the argument encloses; for `band_apply` and the short products small low words and at most 4095 terms (2047 in a short product); for G at most 40401 keys, amplitudes at most 2³⁸⁰, the roots of unity enclosed, and the two facts above. These two are supplied by `PartC.torusStatement`: from the data and library facts of a run (`TorusData`: at most 40401 keys, the text of `torus_matrix` and `ball_product`, no report, L3 and L4 for the roots) it proves the upper bounds for all amplitudes with finite radii of at most 2⁴⁰⁰, and the radii of the torus matrix. `PartC.torusWitness` shows a run with these data and a result, so the statement is not empty.

## 4. The values of one key

**Basis functions.** Take one cell of a mesh. The interior functions of `orbit/bases.py:165-177` are an orthonormal system of polynomials of degree ≤ 48 on [−1,1]. So the sum of their squares is at most 49²/2, one of them is at most 34.7, and by Cauchy and Schwarz the sum of their moduli is at most 7·34.7 < 243. The functions for the ends are at most 1, 0.4 and 0.07 for the derivatives of order 0, 1, 2, and they get factors ≤ 1, 10, 100 (d); at each point their sum is at most 20. So the sum of the moduli of all functions is **at most 300**, a single one is at most 35, and there are at most 49.

**Derivatives.** By Markov's inequality a derivative of a polynomial of degree 48 on [−1,1] is at most 48² = 2304 times as large; the same holds for the sum of the moduli.
- In x: each ∂ costs at most 2304/(2·10⁻⁴), with the factors x and q at most X = 1.16·10⁷.
- In t: D = ts∂_t. In a mesh cell ts ≤ min(b(1−a), 1/4) ≤ 200H, so each D costs at most 200·2304. The factors t^{e₀}s^{e₁} add 8.

**The tables with their radii.** By L4 a radius of Arb is below 2⁻⁶⁰ of the number. The largest number in a table can be a third derivative, and eta is taken over the whole table. So eta ≤ 2⁻⁶⁰·35·X³ in x, up to rounding. This raises the bound 300 to T_x = 2.4·10⁶. In t it raises it to T_t = 1100; here s^{e₁} changes at most by 1.51⁴ in a cell.

**The jets.** S is that of section 2: it counts all signatures of the batch with the name, also those without the key. Let J = 10⁶·S·T_x·T_t ≤ 1.9·10¹⁸ (c, S = 682). For each name and key the sum of the scalars, with a times D and b times ∂, has size ≤ J·s^(e₁)·(4.63·10⁵)^a·X^b. The phase factors add for each D at most |w|·|K| ≤ 8000 and smaller terms, since |K|, |Z₀| ≤ 40, |DK| ≤ 20, |D²K| ≤ 15.4. So a factor 4.8·10⁵ for each D is enough.

**The slots.** Put these numbers into the formulas under `slots` and `spherical` on the page `orbit/defect_program.md`, with + for each sign. Both types of keys are covered. For the state and the tangents:

| amplitude of one key | bound | the largest term |
|---|---|---|
| velocity | 1.2·10⁷·J·s ≤ 3·10²⁵·s | ∂(q·psi) |
| R·curl | 1.4·10¹⁴·J·s ≤ 3·10³²·s | ∂²(q·psi) |
| slots 12 to 14 | 6.7·10⁴⁰·J·s ≤ 2·10⁵⁹·s | R⁻²·(k/q)·∂(qC), with 1/R ≤ 2.6·10⁷·s, k/q ≤ 2.1·10¹² as sizes |

The velocity of a force has s² in place of s, that of an adjoint field s³ (h).

**In Lean.** `Common.Lengths.basis_tables`: at most 49 functions, the sum of their moduli ≤ 300, one ≤ 35; a table in x has, with eta, sums ≤ T_x·X^o with T_x = 2.5·10⁶ and X = 2.32·10⁷ (here 2.4·10⁶ and 1.16·10⁷), o the order of the derivative; a table in t has sums ≤ T_t·s^(e₁)·A^d with T_t = 1200 and A = 9.3·10⁵ (here 1100 and 200·2304), d the number of factors D. It assumes the data tests on the mesh as exact, L4 as in section 6 and a finite eta. With L4 in that form an entry can carry two radii, one in the stored number and one in eta; then T_x = 2.4·10⁶ and T_t = 1100 do not follow, and Lean's numbers are the ones proved. `Common.Lengths.values_of_one_key`: at most 682 scalars, and for one key, with s^(1+e), e = 0, 1, 2: velocity 3·10²⁶ (above 3·10²⁵), R·curl 2·10³⁴ (3·10³²), slots 12 to 14 10⁶² (2·10⁵⁹), their part with κ 10²⁹. No size of a jet, a slot or eta is assumed. It assumes the data tests, tables of the form above, node balls with radius at most 1% (L4), finite radii of 1/q and 1/R, and 48·S ≤ 32764; so the bound 682 is the CUDA limit divided by 48 bytes and nothing more. A scalar in the statement either has the exponent of s that row h gives for the kind of the field, or all its coefficients are 0. The second case is needed: `plan_linear` (:811) computes tangents, forces and adjoints in one batch, with the signatures of all, and a field without a signature gets zero coefficients (`orbit/defect_program.py:366-374`); such a jet is at most 10⁻¹⁰⁰ (`jet_size_zero`). `PartC.witness` shows a cell and a key that satisfy all hypotheses, for e = 0, 1, 2.

*By hand:* the formulas are written from the program (`Formulas.lean`); no theorem says that they are its trees. For k = 0, for a name without a scalar, and in a batch with only the pressure, the program leaves out terms that are exactly 0, where the Lean formula computes with a zero ball. This changes no bound: by the rules of section 3 the bound of a sum or product does not grow if a term is left out. For the factors 2 and 4 in `dx_q` and in the second curl the program uses `scale2` and not a product (`arith/balls.py:395-412`); the sets of balls in `KeysOrder.lean` hold both forms (`timesNum`). The jets in Lean read tables with all 4 rows in x and all 7 in t; the program makes them only with the rows that the kernel needs (`orbit/defect_program.py`, `evaluate_batch`), so its eta is the largest over fewer entries. `basis_tables` is proved for every choice of rows and gives the same bounds, and the size of a jet uses only these.

## 5. The rows

**Result (`Common.Lengths.rows`).** In a run that ended with PASS every length and every error length in the five tables is at most:

| rows | largest size of an entry | limit for length and error length |
|---|---|---|
| F in "centre_tests" (:1071) and "tangent_tests" (:476) | 13·10⁸² | 10⁸⁸ |
| ζ, times weight, q and 2, in all tables but the third | 14·10⁴³ | 10⁵⁶ |
| "second_order_tests", first row: R·curl of a tangent | 9·10⁴⁰ | 10⁴⁸ |
| "second_order_tests", second row: weight·(q/R)·(v×ζ) | 21·10⁹⁰ | **10⁹⁶** |
| "linear_tests": velocity of tangents and forces | 3·10²⁶ | 10³² |
| "kappa_tests": the same times w/2 | 32·10²⁷ | 10³⁵ |

The largest entry times 16000 gives at most 3.4·10⁹⁵, which is below 10⁹⁸ by a factor of about 3000.

**Result (`Common.Lengths.lengths_suffice`).** So every length is at most 10⁹⁸, and over all calls of one entry, fewer than 1.84·10¹¹ in all parts of a pass, the sums enclose: |Σα·γ − ΣM| ≤ (1−3u)·ΣP + 10⁻⁴⁶, with M and P the held middles and radii of the parts. Each radius of a table is at least 10⁻³⁰, by a data check (`defect/ranges.py:105, 304-310`), so 3u·ΣP pays 10⁻⁴⁶. So conclusion 1 of `add_pairing` holds for these tables without a condition on the lengths.

**Why.** A row has n < 2·10⁸ entries, so its length is at most 14143 times its largest entry. The same holds for the error length:
- Rows from `analyse_samples`: for each node and component the error is rms(|l|+r) + rms(h)·allowance, and the allowance is below 5.2·10⁻⁹ for at most 401² angles. This is at most 1.01 times the largest size of a sample.
- All other rows: the error length is the root of the sum of (|l|+r)².

The computed length can be larger than the exact one by the factor 1+4·10⁻⁷ (L5). The weight at a node has size ≤ (b−a)·L₀³·s⁻⁴·(1+e_t) ≤ 5.2·10¹⁶·s⁻³. The angular weight is ≤ 1.

*The same with sharper constants, by hand.*

| rows | largest entry | length and error length |
|---|---|---|
| F in "centre_tests" (:1071) and "tangent_tests" (:476) | G·2·10⁵⁹ + 4·2.6·10⁷·(G·3·10³²)(G·3·10²⁵) + small terms ≤ 1.6·10⁷⁹ | 3·10⁸³ |
| ζ, times weight, q and 2, in all tables but the third | 2·5.2·10¹⁶·3·10²⁵ ≤ 3.2·10⁴² | 5·10⁴⁶ |
| "second_order_tests", first row: R·curl of a tangent | G·3·10³² | 2·10⁴³ |
| "second_order_tests", second row: weight·(q/R)·(v×ζ) | 2.6·10⁷·5.2·10¹⁶·2·(G·3·10²⁵)² ≤ 4·10⁸⁸ | **6·10⁹²** |
| "linear_tests": velocity of tangents and forces | 3·10²⁵ | 5·10²⁹ |
| "kappa_tests": the same times w/2 | 3.1·10²⁷ | 5·10³¹ |

*Small terms in F:* the force, ≤ G·1010·3·10²⁵, and dβ·(w/2)·v, ≤ 40·100·G·3·10²⁵. The factor 4 stands for the four products in ω₀×v₁+ω₁×v₀. *Powers of s:* 1/R gives s, the weight s⁻³, ζ gives s³, the tangents s. In the fourth line this leaves s², so nothing grows near s = 10⁻⁵. In the second line it leaves 1. In the fourth line the program divides by the number of angles; this gain was not used.

With these constants every length and every error length is at most 6·10⁹². Lean takes cruder ones: T_x and T_t of section 4, and sizes rounded up at each step.

*Without the limit of CUDA:* with *memory* alone S < 6.9·10⁹. All rows of one field grow by 1.1·10⁷ at most, those with two fields by 1.1·10¹⁴. The largest length is then below 7·10¹⁰⁶, and one entry loses less than 4·10⁻³⁹. The radii still pay.

A short program that follows the formulas of the slots with + for each sign gave 2.7·10⁹² as the largest length.

**In Lean.** `Statements.lean` holds the two statements, `Parts.lean` cuts them into parts A (F), B (weights, ζ, cross products, R·curl) and C (section 3), and `Suffice.lean` joins them. The balls of a row are members of sets: every ball that the program can make at any node, key, component and sample of the cell, for either order of the operands, any bracketing of a short sum and a term left out. So the statements are stronger than needed. *Hypotheses*, all inside these sets: the data tests a to n, p; the degrees of the test weights (section 2, by hand); at most 401 angles in each direction (:218-220, 263, with b); at least one test key in a pairing; narrow node balls and weight columns (L4); the two conditions of `fma_products.product` on its fault word, as in `add_pairing.contract`. *o* is not a hypothesis: the bounds are asked only where both error lengths are finite. *By hand:* that each row of the program is such a row is read from the text.

## 6. What the estimate needs from the libraries

- L4: a radius of Arb at 300 bits is below 2⁻⁶⁰ of the number. It is used for the tables of basis functions (eta). There it is enough that each radius is below 2⁻⁶⁰ of the *largest* number of the table; near a zero of a function one cannot ask for more. *Specification: `Assumptions.md`, section 8, L4; a count in the source of FLINT 3.6.0, by two readers: the radii are below 2⁻¹⁴⁹ in t and 2⁻¹¹⁰ in x of the largest number.* That count takes degrees up to 48 and the sizes of section 2. For the values at the nodes, the weights and the roots of unity, radii of one per cent would do; they are below 2⁻²⁵⁵. For the tables 2⁻⁵⁶ still gives lengths below 10⁹⁸, and with 2⁻⁴⁸ the radii still pay (lengths below 10¹⁰⁷), both with S = 682.
- L3: `float` of an Arb number is the nearest double. Used for the roots of unity (section 3).
- L5: the library's Euclidean length has a relative error of at most 4·10⁻⁷, besides the loss of very small squares. *Specification: `Assumptions.md`, section 8, L5; source of PyTorch 2.9.1, 1.2·10⁻⁸ for rows with fewer than 2·10⁸ entries.* This is used in the argument of `add_pairing` itself, not for the bounds of the lengths; there a factor 1000 would do no harm.
- The CUDA limit for the arguments of a kernel; or memory in its place.

The number `weight_error` in the records of the passes C, T, Q and L shows the true e_t. It is no longer needed.

## 7. The numbers e_row, m0, m1, m2 of `final.py`

They are made from `pair_F0`, `pair_Fe`, `pair_b` and `m2` of the stage defect, and these come from the five tables. By section 5 the radii of the tables pay for all lost very small numbers. So, in a run that ended with PASS, these balls enclose their exact numbers, and nothing is handed on to `final.py`. The amount 10⁻²⁰ at `final.py:645` is not needed for them. It would be a second payment, for lengths up to 10¹²⁰ (page `final.md`, `last_inequalities`, (f)).

## 8. By hand, and one later test

- Row k of section 2 rests on a test after `final`, which reads the data files again: `Audit/Common/Assumptions.md`, section 8, N27. A possible way without it: `defect/ranges.py:242` limits 1/R at the nodes of the grid of the stage `norms`, which contains the same knots, and `final.py` reads the stage `ranges`. This is not carried out.
- By hand, not in Lean: that the rows of the program are rows of the Lean statement (section 5), that `Formulas.lean` and `Statements.lean` have the formulas of the program (sections 4 and 5), and the degrees of the test weights (section 2). If the text were read wrongly at one of these places, the bounds would be true for other numbers than those of the program.
