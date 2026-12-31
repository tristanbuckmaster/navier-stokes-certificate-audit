# Words that every page may use

A page cites this file instead of explaining a word again. Where another page says something else, this file holds.

## 1. Notation

- u = 2⁻⁵³, η = 2⁻¹⁰⁷⁴ (the smallest double > 0). RN, RU, RD: rounding to nearest, upwards, downwards. "Not finite" means +∞, −∞ or NaN ("not a number").
- A **pair** (h, l) stands for the exact number h + l: high word, low word. (In `weights/` and `bounds/bernstein.py` a pair is a middle and a radius.)
- A **front** is one matrix of the elimination. A **leaf** is the matrix of one cell in one block. (In `arith/balls.py` a leaf is a ball that holds its arrays itself; a page that means this says so.)

## 2. "The ball encloses x"

A real ball is (h, l, r). A complex ball has a pair for each part and one radius. The definition is `Encloses`, `EnclosesC` in `Ball.lean`:

1. r is ≥ 0, or +∞, or NaN, never −∞. (−∞ would claim nothing and still pass a test "r < c".)
2. If r is not finite, nothing is claimed, also not about h and l.
3. If r and h are finite, then l is finite and **small**, and |x − (h+l)| ≤ r. For a complex ball this holds for each part with finite h, and r bounds the modulus of the error over these parts.
4. If r and l are finite and h = +∞, only x ≥ −r is claimed; for h = −∞ only x ≤ r. In all other cases with h not finite nothing is claimed.

**A finite radius does not make h finite.** Who uses h, or |h|+|l|+r as a bound of |x|, must know that h is finite: by a test, or because h enters a number that is tested later.

**Small** means |l| ≤ u|h|, or an excess near 0 that the radius pays: h and l are multiples of a power of two w ≥ η, u|h| > w/2, |l| < u|h| + w, and either r ≥ 2⁷⁴w or r ≥ D + 2w. Here D is the distance of x from h+l, for a complex ball over the parts with finite h.
- In both cases |l| ≤ 2u|h|. **The converse is false:** with |l| ≤ 2u|h| alone and radius 0 the product of two balls can miss the exact product by 1.218 times its radius (example on `arith/kernels/balls.md`; computed again in fractions for this page).
- *Where the excess comes from:* (1) `ball_scale2` rounds h and l separately, and near 0 the low word can go up by one unit w. It adds 2⁻¹⁰⁰⁰ to the radius: the first payment. (2) The program tests balls from outside with |l| ≤ RN(u|h|), and near 0 this lets an excess below η pass. If r ≥ D + 2η, the ball still encloses x (`Encloses.of_rounded_test` in `Ball.lean`): the second payment. With radius 0 this test alone is not enough near 0.
- *Why the payment is enough:* the excess e of one factor costs a product at most 4100u·e·|other factor|. As e is at most 2⁻⁷³r plus the unused part r − D, the radius of the product has more than this to spare ((B2), (B5) on `arith/kernels/balls.md`).
- *What needs "small":* `ball_mul`, `ball_inv`, `band_kernel`, the one-pass matrix product, and `accumulate` with a complex factor. For sums, integer products and two-pass products |l| ≤ 2u|h| is enough. Then the page writes "|l| ≤ 2u|h|" and not "encloses".

A *disc* or a pair (m, r) without a low word encloses x if |x − m| ≤ r. "With reserve" is defined on the page that uses it.

## 3. The loss λ of very small numbers

A product, quotient, power or root that is not 0 but below 2⁻¹⁰²² has no small relative error; its error is up to η. Sums and differences lose nothing there. **λ(X)** is the total absolute effect of such losses on the number X: the page proves "exact value ≤ X + λ(X)", and somebody must add λ(X). A line that adds an amount does not show that the amount is enough. (Where λ is already an eigenvalue or a budget, write "the loss of X".)

| stage or file | who pays | state |
|---|---|---|
| `arith/kernels/balls.cuh` | each radius of a product or a scaling contains 2⁻¹⁰⁰⁰ | on the page |
| `elimination/`, leaves | least amounts 2⁻⁹⁰⁰ (`elimination/stored_forms.py:41`) and 2⁻⁶⁰⁰ (`arith/front.py:477`) | on the pages |
| `bounds_second_model`, `cell_models`, `holds`, `weights`, `exterior` | the range monitor in the lines that it watches (`Assumptions.md`, section 4), 0 events demanded at `final.py:241-243`; elsewhere least amounts such as 10⁻¹⁴⁰ | page by page |
| budgets and charges of the modes | the second computation in `checks/underflow.py`, limits demanded at `checks/side_conditions.py:616-624` | on the page |
| `norms` | 10⁻²⁰, added at `final.py:554, 570-572, 586` | shown by hand to be enough: the loss is about 10⁻²¹ (`adjoint/norms.md`, `norm_bounds`) |
| `adjoint` (`delta_adj`) | 10⁻²⁰, added at `final.py:569` and `checks/clauses.py:233` | shown by hand to be enough, in a run in which the stage `ranges` passed: `delta_adj` loses at most 10⁻³¹ (`adjoint/adjoint_defect.md`, `cell_bounds`, Why (m), and `dual_norm_bounds`). No limit for the derivatives of the cut-off χ has to be tested, because its knots are doubles |
| `defect_projected` | 10⁻²⁰, added at `final.py:573` | shown by hand to be enough on this data. It needs an upper limit of the row weights and the condition (M) on the mesh; no line tests them, but this data keeps them (`LIMITS.md`, rows 28 and 34) |
| `defect`: x\*, x\*_box | the bounds themselves, loss included, in a run that ended with PASS | on the page `defect/defect.md`, `defect_bounds` |
| the pairings: e_row, m0, m1, m2 | no amount of their own. Their radii pay, for rows of any length, except in calls of `add_pairing` in which one row is very small but not 0 (`orbit/box.md`). There the radii pay for lengths of the other row up to 10⁹⁸, and the one 10⁻²⁰ at `final.py:645` for all four numbers up to 10¹²⁰ (`final.md`, `last_inequalities`, conclusion (f)) | shown by hand to be enough, in a run that ended with PASS: the lengths are at most 6·10⁹² (`Lengths.md`). No line tests them. It uses L4, in a weak form, and L5 of `Assumptions.md` |

Every number that `final.py` takes without an amount of its own must be a full bound, loss included, on the page that makes it.

## 4. Suppliers

*A certified run* is a run of the program that ended with PASS. *The certified run* is the one computation with the full data of the certificate whose results were checked (`CUDA.md`, section (d)).

An assumption needs one of these. Everything else is not supplied, except two kinds with a mark of their own: **[warning]**, a condition that no line tests but that the certified run keeps, by its data (`LIMITS.md`, section 3), and **[glue]**, what is taken for granted of glue: code that moves files, names things, calls other files and coordinates streams and buffers (`Assumptions.md`, section 8, N27).

1. **A test** before the use: the line, and what a pass implies, also for NaN and ±∞.
2. **The contract of another function**: of the caller (then all calls), or of a function that is called. The other page must conclude the thing.
3. **A check of the data**: the line and the quantity.
4. **A specification**: the entry in `Assumptions.md`. A theorem from outside also needs an entry or a reference.
5. **A later test**, in the same stage or in a later one.

*Memory* supplies a size only for arrays that must lie on the card or the disk at one time, with the arithmetic; never the number of terms of a sum collected over cells or processes.

**When a later test counts.** The statement is then only: "in a run that ended with PASS this was true". The page shows three things.
- *The end needs the test.* PASS is printed only at `driver/run.py:282`, after the loop `:272-275` over all stages; a failed test ends in FAIL (`:276-279`). This covers also `clauses` and `side_conditions`, which come after `final`. If only the numbers of `final` are meant, `final` must read the stage: `driver/run.py:234-237`, `final.py:805-807`. A stage that is already complete is passed over (`:273`), so the working folder must have been new.
- *It tests the same thing.* It reads the stored number. Or it computes it again; then the page says why both agree, or why a difference does no harm.
- *No circle.* The test does not rely on what it is to supply.

## 5. A failed test

`require` raises an error if the condition is false (`arith/checks.py:8-11`), so the call returns **nothing**. NaN makes every comparison false except "≠": "require(x < c)" stops for NaN, "require(not x > c)" does not.

- Normally the unit then has no result, and the run ends with FAIL (`driver/worker.py:401-409`).
- The program catches the error and goes on at `cells/block_leaves.py:249, 304, 339, 378, 394` and `elimination/numeric.py:346`. Lack of memory is caught at `adjoint/adjoint_defect.py:571`, `elimination/numeric.py:52`, `elimination/block.py:288, 310`.
- After a catch, arrays that the call was overwriting have unknown contents, the fault word may still carry bits, and tables stored for later use may be incomplete. Inputs may be used again only if the page shows that the call did not change them.
- A kernel does not stop at a failure. It sets a bit in the **fault word**, which is tested later. "No fault reported" means: no bit was set by this call. A passed test shows it if all the work ran on one stream and nothing cleared the word in between (`FaultWord.lean`). With several streams, as in `elimination/factor.py`, one more fact is needed: nobody changes the word in separate steps while another stream works. This is shown by reading (`Assumptions.md`, section 8, N27 (e)).
