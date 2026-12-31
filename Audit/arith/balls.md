# arith/balls.py

This file calculates with numbers that are known up to an error. A *ball* is a triple (h, l, r): the middle h + l, kept as two doubles, and the radius r.
What "encloses", "small" (for the low word l), u, η and RN mean is said in `Audit/Common/Words.md`, sections 1 and 2; clause (a) on the page `arith/kernels/balls.md` is "small". Where a place knows or needs only |l| ≤ 2u|h|, this page writes that and not "small". `Assumptions.md` is short for `Audit/Common/Assumptions.md`.
`Exact` is a complex number with rational parts, without error. `Ball` is a formula in arrays of balls and exact constants. It is a *leaf* if it only holds three arrays. Any other formula is calculated when its value is needed: one program for the card is written for the whole formula.
The file also has: sums over the card, tables of piecewise polynomials times coefficients, matrix products (by whole numbers modulo primes, or by short sums), and adding a matrix into a stored one.
The results go to `orbit/`, `bounds/`, `defect/`, `adjoint/` and, through `arith/backends.py`, to `cells/`.

## `Exact.__init__` (lines 100-108)

Makes the number re + i·im with two rational parts, and copies the mark `literal`. A fraction is taken as it is, a whole number and a finite double are converted without error (a double by its binary value), a decimal text by its decimal value. Infinity and "not a number" raise an error, so no object exists (*specification*: Python, `Fraction`). The mark never changes the value. It only decides which program text is written: products with ±1 and with powers of two are simplified (lines 404-409), and equal constants share one place (line 549).

**Assumes.** The parts are fractions, whole numbers of Python, or doubles that are themselves the wanted numbers. Nothing here tests this. There is one trap: a 64-bit whole number of NumPy stays 64 bits wide inside the fraction, and later products could then wrap around. `Exact.of` protects against this (line 115), a direct call does not. *Caller*, all direct calls outside this file:
- `cells/band_closing.py:89, 103, 105, 108, 149, 151, 159, 308, 497`; `cells/cell_form.py:254, 447, 448, 450, 472, 473, 488, 490, 768, 773, 774, 777, 778, 783, 784, 785, 786, 787, 1032, 1034, 1097, 1131, 1180, 1397, 1398`; `cells/cell_geometry.py:305, 654, 725, 750`; `cells/elimination.py:190, 234, 362, 478`;
- `orbit/box.py:865`; `orbit/defect_program.py:86, 89`; `orbit/polynomials.py:25`; `bounds/cylinder_jets.py:13`; `bounds/traced_modes.py:29, 100, 447`; `bounds/second_model_state.py:47`; `bounds/cell_polynomials.py:49`; `adjoint/adjoint_defect.py:50`; `arith/backends.py:223`.

They pass written numbers, fractions, doubles, and whole numbers built from the symmetry order m and the indices of modes. These are whole numbers of Python: m is tested at `data/read.py:183` for a field and read from JSON text at `data/read.py:827-834` for the cells (there nobody tests that it is whole, see `count_summary` in `count/count.py`; for the arithmetic here this does not matter); the indices are converted at `data/read.py:714, 944, 948` or come from a Python range (`cells/block_leaves.py:234`, `cells/block_zero.py:397`). That a double is the wanted number, and not a rounded one, is the business of each caller.

**Open.** Nothing.

## `Exact.of` (lines 111-120)

Reads a value as an exact constant. An `Exact` is returned itself. A whole number or fraction, also one of NumPy, is converted through whole numbers of Python, so nothing can wrap around. A real number is converted to a double and then taken by its binary value; this is exact for numbers of 64 and 32 bits. A number of 80 bits would be rounded, but no caller passes one (the program uses them in `weights/functions.py` and `bounds/bernstein.py`, which do not call this). A complex number is taken by its two parts. Infinity and "not a number" raise an error. For anything else, for example a `Ball` or an array, the result is `None`; the callers in this file (lines 133, 141, 147, 153, 171, 177, 373, 386, 391, 396, 417, 423) then try `Ball` or refuse the operation. Other callers: line 1159, `arith/backends.py:222`, `orbit/polynomials.py:43`, `bounds/traced_modes.py:60`, `cells/cell_form.py:233, 235, 253, 994, 998`. They use that the value is unchanged. The mark `literal` is set for every number that was not yet an `Exact`.

## `Exact.zero` (lines 122-123)

True exactly if both parts are the rational number 0. There is no rounding and no tolerance. Used to leave out terms that vanish exactly: lines 377 and 400, `cells/band_closing.py:169, 212`, `orbit/polynomials.py:30`, `bounds/traced_modes.py:45`, `bounds/cylinder_jets.py:92`.

## `Exact._sum` (lines 125-130)

For two constants a, c and a sign s = ±1 it gives a + s·c, exactly, in both parts. The result is marked `literal` only if both are. Used by the three operators below with s = 1 or s = −1 and with nothing else.

## `Exact.__add__` (lines 132-136)

a + c, exactly, where c is read by `Exact.of`. The same function serves for c + a (line 138). If c is not a number, the operator refuses and Python asks the other operand; for a `Ball` this leads to `Ball.__add__`. Callers use only the exact value, for example the sums of coefficients in `orbit/polynomials.py:61, 82` and `bounds/traced_modes.py:65, 84`, and factors in `cells/cell_form.py:783, 784, 1131`.

## `Exact.__sub__` (lines 140-144)

a − c, exactly, where c is read by `Exact.of`; it refuses as `Exact.__add__` does. Callers use the exact value.

## `Exact.__rsub__` (lines 146-150)

c − a, exactly, for a number c that stands on the left. This is the form 1 − ε in the factors 1/(1 − ε) of `cells/elimination.py:190, 234, 362`, `cells/band_closing.py:497` and `cells/cell_form.py:1180`. There ε is a double that bounds an error. The constant is then exactly 1 − ε for this double; that the double is large enough is shown where it is computed.

## `Exact.__mul__` (lines 152-160)

The product of two constants, exactly, with the usual rule for complex numbers. If both imaginary parts are 0, only the real parts are multiplied. The same function serves for a factor on the left (line 162). The result is marked `literal` only if both factors are. If the other factor is a `Ball`, the operator refuses and `Ball.__mul__` does the work. Assumption: the numerators and denominators do not wrap around, see `Exact.__init__`. Callers use the exact value.

## `Exact.inv` (lines 164-168)

1/z, exactly. For real z it is 1/re. Otherwise it is (re − i·im)/n with n = re² + im², and n > 0 because im ≠ 0. For z = 0 Python raises its error for division by zero. This is not the error of `require`, so the places in `cells/block_leaves.py` that catch a failed `require` (line 36 there) do not catch it, and the task ends without a result. Used by lines 174, 179 and 420.

## `Exact.__truediv__` (lines 170-174)

a/c. For a number c this is a times the exact inverse of c, exactly; c = 0 raises an error. If c is a `Ball`, the result is the formula a · (1/c), and `Ball.inv` and its kernel show that c is not 0. Anything else is refused. Callers use the exact value, for example `cells/cell_form.py:488, 490, 773, 783, 784, 786, 787`.

## `Exact.__rtruediv__` (lines 176-179)

c/a for a number c on the left: the exact inverse of a, times c. a = 0 raises an error. This is the form 1/`Exact`(..) in `cells/elimination.py:190, 362`, `cells/band_closing.py:308, 497` and `cells/cell_form.py:777, 778, 1032, 1034, 1097, 1131, 1180`.

## `Exact.__neg__` (lines 181-182)

−z, exactly; the mark is kept. Used by `Ball.__sub__` for constants (line 388), `orbit/polynomials.py:68`, `bounds/traced_modes.py:71`, `cells/cell_form.py:233, 235, 253, 994, 998, 1131` and `cells/elimination.py:193, 371, 372`.

## `Exact.conj` (lines 184-185)

The complex conjugate, exactly; the mark is kept. No direct call was found. It exists so that a coefficient may be a constant or a `Ball`.

## `Exact.__pow__` (lines 191-194)

zⁿ for a whole number n ≥ 0, exactly, by n products; n = 0 gives 1. For a negative or a broken n the recursion does not end, and Python stops with an error, so there is no wrong value. The only call found is the square in `cells/cell_form.py:490`.

## `Exact.__getitem__` (lines 196-197)

A constant is the same at every place of an array. So picking entries, or adding an axis, gives the constant itself. Used where a coefficient may be a constant or an array: `bounds/traced_modes.py:93`.

## `rational_to_ball` (lines 203-220)

**Assumes.**
- x is a fraction or a whole number, with whole numbers of Python inside. *Caller*: lines 553, 555, 1170, 1171 pass the parts of an `Exact`; `cells/elimination.py:430`, `orbit/defect_program.py:279` and `defect/defect.py:363` pass fractions (made at `defect/defect.py:396, 406, 407`); so does `orbit/box.py:280` (from `orbit/box.py:452`). A double has no numerator and raises an error.
- `Fraction` of a finite double is its exact value; for infinity it raises an error. `math.nextafter` gives the next double. *Specification*: `Audit/Common/Assumptions.md`, section 6 and section 8, N33.
- `float` of a fraction gives the nearest double. For the radius a weaker fact is enough: one of the two doubles next to the number, or the number itself if it is a double. For r ≥ e it is enough that the result is a neighbour of the exact value; for a small l with 0 < |h| < 2⁻⁹⁶⁹ rounding to nearest is needed. *Specification:* `Assumptions.md`, section 8, L10; source of Python 3.13.

**Concludes.** The only output is the triple (h, l, r); the table `_BALL_OF_RATIONAL` (line 200) also gets the entry x → (h, l, r). For a finished call:
- h, l, r are finite doubles, r ≥ 0 and |x − (h+l)| ≤ r, in exact arithmetic.
- |l| ≤ u|h|, so l is small and the triple encloses x. For |h| ≥ 2⁻⁹⁶⁹ and for h = 0 this follows from the test in line 215 alone, because then RN(u|h|) = u|h|. For smaller h ≠ 0 the test gives only |l| ≤ RN(u|h|) ≤ 2u|h|, and |l| ≤ u|h| needs that `float` rounds to nearest. The radius would not pay for an excess there.
- |l| ≤ RN(u|h|). So the triple passes the later tests in line 280 and at `orbit/cell_grid.py:38`.
- If r = 0, then x = h + l exactly. If also l = 0, then x = h. `accumulate` uses this (line 1172).
- x = 0 gives (0, 0, 0).

Both branches are covered: a stored triple was made by an earlier call for the same x. If |x| is too large for a double, Python raises an error and there is no result.

**Computes.** The exact object is x itself.
- h = RN(x), l = RN(x − h), where x − h is an exact fraction
- e = |x − h − l|, an exact fraction
- r = RN(e), or the next larger double if RN(e) < e, compared exactly
- test: |l| ≤ RN(u|h|)

**Why.** r ≥ e by the last comparison, if RN(e) is a neighbour of e. If r = 0 then e = 0, since r would have been raised otherwise. RN(t) ≤ 2t for t = u|h|: for t ≤ η/2, RN(t) = 0, and for t > η/2 rounding at most doubles t. Let `float` round to nearest. With 2ᵏ ≤ |x| < 2ᵏ⁺¹ and k ≥ −1021, |x − h| ≤ u2ᵏ ≤ u|h|, and u2ᵏ is a double, so |l| ≤ u2ᵏ ≤ u|h|; for smaller |x|, |x − h| ≤ η/2, so l = 0. Then the test does not fail either.

**Used by.** Lines 553, 555 (constants of a generated program), 1170, 1171 (the factor in `accumulate`); `cells/elimination.py:430` (frequencies); `defect/defect.py:363` (matrices of the program data); `orbit/box.py:280`; `orbit/defect_program.py:279` (the numbers 1/k). All use the enclosure. The last four build arrays from the triples.

**Open.** Nothing.

## `Ball.leaf` (lines 256-266)

**Assumes.**
- h holds numbers of 64 bits, real or complex, and is not marked "to be conjugated later". *Test*, lines 257-258.
- l and r, if given, have the shape of h and the same steps in memory along every axis longer than 1. *Test*, lines 259-265. So one index finds the three parts of one entry.
- l has the type of h, r is real with 64 bits, l and r are not marked "to be conjugated later", and no part is marked "sign to be changed later". This is **not tested**. The generated programs read raw memory, so they would not see such a mark. *Caller*: in every call listed below the three parts come from one array, or from the same operation on all three, or l and r are new zeros.
- The three arrays lie on the card. This is **not tested**. *Caller*: in all calls below the arrays are made on the card or are parts of arrays there.
- The arrays enclose the wanted numbers; this contains that l is small. A missing l or r counts as 0 (`arith/kernels/balls.cuh:232, 233, 242-249`). *Caller*, in four groups:
  1. *The pair h + l is itself the number meant, r = 0*: `arith/backends.py:218, 328`; `cells/elimination.py:117, 207, 230, 273, 288, 290, 321, 322, 450, 514`; `orbit/box.py:418, 510` (second factor), `858, 864, 1093`; `orbit/torus.py:67`; `orbit/defect_program.py:388`; and lines 824, 828 here. At `cells/elimination.py:288, 290` an approximate inverse is refined; any numbers with small l are allowed, since the residual is enclosed afterwards (line 291 there). l is not 0 at four of these places. At 290 it is an output of `evaluate`. At 321 it is the low word of the given ball. At 207 and 230 the pair comes from `form_below_ball` (`arith/front.py:455`); off the diagonal its words are those of the ball it was given, on the diagonal `add_to_diagonal` gives |l| ≤ u|h|. If the radius of the given ball paid for a low word, it is gone now. So for 207 and 230 only |l| ≤ 2u|h| is claimed; `evaluate` shows that this is enough.
  2. *Entries of enclosures that exist already, cut or laid out anew*: lines 308, 335, 541 here; `arith/backends.py:279, 287, 336`; `cells/cell_form.py:903`; `orbit/torus.py:68, 111`; `orbit/box.py:118, 229, 372, 417, 448, 479, 510, 856, 1074, 1092`; `orbit/suprema.py:228`; `defect/projected.py:320, 336`; `adjoint/second_model.py:136`. At `arith/backends.py:287` the new radius is RN(RN(r₁+r₂)(1+2⁻⁵¹)) ≥ r₁+r₂.
  3. *Results of a kernel*: lines 790, 1046, 1068, 1124 here. The contracts of `band_apply`, `_direct_product`, `_direct_batch`, `short_product_batch` must give the enclosure. At lines 840, 884, 1194 the leaf is only the middle of a product or of a pair; the error is added by the operation `widen` or stands in the third array. The sections `ball_product`, `ball_product_sharp`, `ball_of_pair` must say this.
  4. *Stored enclosures made with fractions or with Arb*: line 284; `arith/backends.py:213` (tested at 208-211 there); `orbit/cell_grid.py:42` (tested at 35-41 there); `orbit/defect_program.py:402` (made at 280-282 there); `cells/elimination.py:433` (from `rational_to_ball`); `orbit/torus.py:60` (from `roots_of_unity`); `cells/block_zero.py:217` and `cells/block_leaves.py:429` (maps of the skeleton). In the last three calls the size of l is not tested at the call. `roots_of_unity` concludes |l| ≤ u|h|, since `float` of an Arb number rounds to nearest (`Common/Assumptions.md`, section 8, L3). The maps enter only `short_product` and `short_product_batch`. There `_check_normalised` (lines 1010-1020) compares |l| with 2u|h| and sets a bit of the fault word if it is larger; the call itself goes on. These products take the two-pass way, for which 2u is enough (see `short_product`).

**Concludes.** The only output is a leaf with exactly these arrays, the shape of h, and "complex" if h is complex.
- It encloses X entry by entry if the arrays do. No number is changed.
- The arrays are **not copied**. Whoever writes into them later changes the ball, and must show the enclosure again. The callers rely on this: `cells/elimination.py:230-234` builds a ball on given arrays and lets `accumulate` write into them. All places that write into the arrays of a ball are listed under Why of `evaluate`. At one of them, `cells/elimination.py:541-543`, the new l has only |l| ≤ 2u|h|; `evaluate` shows that this is enough.
- Not tested: that h is finite, that r ≥ 0, that l is small. If a test fails, no object is made and the given arrays are unchanged.

Leaves are made without this function, and so without its tests, at two places: line 1096 (`short_product`, new arrays of one shape) and lines 490-491 (`evaluate`, output arrays of the generated program).

**Computes.** Nothing; it stores three references.

**Why.** The claim about X is the assumption about the arrays. Equal shape and equal steps give the same place in memory, counted in entries, for the three parts of an entry.

**Used by.** The calls listed above; these are all.

**Open.** Nothing.

## `Ball.from_data` (lines 269-284)

**Assumes.**
- The arrays hold numbers of 64 bits (l and r of the types that belong to h). For h this is *tested* in line 257. For l and r it is not tested. *Caller*: `defect/defect.py:364`, `orbit/polynomials.py:36` and `bounds/arb_tables.py:27` cut one NumPy array of doubles into three; `bounds/arb_tables.py:40` does the same for line 734; `bounds/second_model_state.py:36` passes no l and no r. Line 734 is also reached from line 746 with parts of an existing table.
- (h, l, r) encloses the wanted number before the call. *Caller*: `defect/defect.py:363` by `rational_to_ball`; `orbit/polynomials.py:35` by `arb_to_ball`; `bounds/arb_tables.py:26` by `ball_pair`; `bounds/second_model_state.py:36`: the entries of the matrix kept there are themselves the numbers meant, r = 0. At line 734 no radius is given; there the pair is only a middle, and the error is kept apart as `kappa` and `eta` (`BandTable.__init__`, `band_apply`).
- Copying to the card and removing gaps changes no number; products on the card round to nearest, also for very small numbers. *Specification*: PyTorch, CUDA, IEEE 754.

**Concludes.** The only output is a leaf on the card with the same numbers, stored without gaps. For a finished call:
- every h is finite, in both parts;
- |l| ≤ RN(u|h|) in each part. For |h| ≥ 2⁻⁹⁶⁹ and for h = 0 this is |l| ≤ u|h|. For smaller h it is only |l| ≤ 2u|h|, and that l is small must come from the maker of the triple: `rational_to_ball` gives |l| ≤ u|h|, `arb_to_ball` and `ball_pair` add 10⁻³²⁰ > 2000η to the radius, which pays for the excess. A value of l that is infinite or "not a number" fails the test;
- r ≥ 0; "not a number" fails, +∞ passes and then claims nothing;
- so the leaf encloses what the given triple enclosed.

An array that lies on the card without gaps already may be shared, not copied. If a test fails (line 283), there is no result. Empty arrays pass.

**Computes.** The three tests, in this order: h finite; |l| ≤ RN(u|h|), if l is given; r ≥ 0, if r is given.

**Why.** Each comparison is false for "not a number", and all entries must pass. RN(u|h|) = u|h| for |h| ≥ 2⁻⁹⁶⁹, because the product is then a double. The bound 2u|h| is as in `rational_to_ball`.

**Used by.** Line 734; `bounds/arb_tables.py:27`; `bounds/second_model_state.py:36`; `defect/defect.py:364`; `orbit/polynomials.py:36`.

**Open.** Nothing.

## `Ball.view` (lines 306-308)

**Assumes.** The map f does the same with the three arrays: each entry of the result is one entry of the given array, or its complex conjugate, or a fixed 0, with the same choice for h, l and r. *Caller*. All maps in the program were read. They pick rows, columns or entries, cut, change the shape, exchange axes, repeat, or copy. Two kinds also conjugate:
- the conjugate transpose, at `arith/backends.py:324` and `cells/cell_form.py:196, 1091, 1092`;
- `_hermitian_lower` (`cells/elimination.py:44-46`, used at 165 and 306 there): it keeps the lower triangle with the diagonal and puts the conjugate of the lower triangle above it. It forms sums, but in each entry one summand is 0, so they are exact.

**Concludes.** Outputs: a new leaf, and `self`, which becomes a leaf if it was a formula (its value is calculated first).
- If `self` encloses X, the new leaf encloses f(X). For `_hermitian_lower` this is the matrix with the lower triangle of X and its conjugate above. It is Hermitian if the diagonal of X is real.
- A conjugated number has the same error modulus and low words of the same size, so r is right without change and l stays small.
- The new leaf may share memory with `self`; an entry may appear several times.
- `Ball.leaf` tests the layout of the result. A map that leaves h "to be conjugated later" is refused there.

**Computes.** Nothing beyond the value of the formula (`evaluate`).

**Why.** For each entry the triple (h, l, r) is moved as a whole, or h and l change the sign of their imaginary parts. |x̄ − (h̄ + l̄)| = |x − (h+l)|.

**Used by.** Line 313; `arith/backends.py:232, 313, 321, 342`; `cells/block_zero.py:226, 236, 238`; `cells/block_leaves.py:429`; `cells/elimination.py:522, 523, 526, 534`; `cells/suprema.py:225, 226`; `orbit/box.py:104, 231, 509, 861`; `orbit/cell_grid.py:221, 238, 244, 300`; `orbit/defect_program.py:390, 392`; `orbit/suprema.py:186, 230`; `defect/projected.py:307`. All other uses in `cells/` go through `arith/backends.py:232`.

**Open.** Nothing.

## `Ball.__getitem__` (lines 310-314)

Picks entries. For a leaf, for a formula whose shape is not one-dimensional, and for every index other than the two below, it is `Ball.view` with this index: the formula is calculated first, and the entries are moved. For a one-dimensional formula of length n and the index "all, new axis" or "new axis, all", nothing is calculated. The function `_reshaped` (lines 316-342) builds the same formula again with columns (n, 1) or rows (1, n) as leaves; constants stay. Every operation acts entry by entry, so the new formula has at (i, 0) or (0, i) the same triple as the old one at i. A symbol, that is a place for data that are given later, gets a new name: the old one with the mark "column" or "row" added.

**Assumes.** The data given later for the new name are the old data as column or as row. *Caller*: `bounds/cell_polynomials.py:177` does this for every symbol that is not a coefficient, in the expressions built at `bounds/cylinder_jets.py:64, 65, 66, 68` and `bounds/traced_modes.py:401, 444, 445, 446`. These are the only one-dimensional formulas that are indexed before they are calculated. All other uses are cuts or new axes of leaves and of formulas with two or three axes, for example `orbit/cell_grid.py:249, 297`, `orbit/box.py:127, 366, 447, 454, 862-864`, `orbit/torus.py:114`, `orbit/suprema.py:232-235`, `defect/projected.py:329, 332`, `arith/backends.py:259, 261`, `cells/block_zero.py:228`, `cells/elimination.py:440, 441, 452, 478`.

**Open.** Nothing.

## `Ball._unary` (lines 344-346)

Makes the formula "operation applied to this ball", with the same shape; it is complex if the ball is, unless the caller says otherwise. Extra numbers are stored with it. No number is calculated. The table in lines 21-33 names the function on the card for each operation. Used at lines 351, 354, 358, 362, 366, 403 and 409. The caller must name an operation of the table and state correctly whether the result is complex: real and imaginary part are real (358, 362), multiplication by i is complex (403).

## `Ball.__neg__` (lines 348-351)

The formula −x. For x = −y it gives y itself, which is the same number. The function on the card changes the signs of h and l and keeps r (`arith/kernels/balls.cuh:56, 57`), so there is no rounding, and the result encloses −X. Used at lines 388, 393 and 406, `orbit/polynomials.py:68`, `bounds/traced_modes.py:71`, and in formulas of the callers.

## `Ball.conj` (lines 353-354)

The complex conjugate. A real ball is returned itself. For a complex ball it is a formula; the function on the card changes the sign of the imaginary parts and keeps r (`arith/kernels/balls.cuh:60`), without rounding. The result encloses the conjugate, because the modulus of the error is the same. Used at `cells/cell_form.py:826`, `cells/cell_geometry.py:159`, `cells/elimination.py:470`, `orbit/torus.py:46`.

## `Ball.real` (lines 357-358)

The real part. A real ball is returned itself. For a complex ball the function on the card takes the real parts of h and l and keeps r (`arith/kernels/balls.cuh:67`), without rounding. The result encloses Re x, because |Re x − Re(h+l)| ≤ |x − (h+l)| ≤ r. The formula is marked real. Used at `orbit/box.py:290` and `adjoint/second_model.py:75` to form |a|² as (Re a)² + (Im a)².

## `Ball.imag` (lines 361-362)

The imaginary part, in the same way (`arith/kernels/balls.cuh:68`): h and l are the imaginary parts, r is kept, and the result encloses Im x. For a real ball the result is the exact constant 0, an `Exact` and not a `Ball`. It has no shape and no arrays, so it may only be used inside a formula. The two callers, `orbit/box.py:290` and `adjoint/second_model.py:75`, use complex balls.

## `Ball.inv` (lines 364-366)

This method and the next eight build an expression. An expression is a finite tree. Its leaves are arrays of balls, exact constants, or named empty places (symbols) that get an array later. Its inner nodes are operations. Put exact numbers at the leaves; then the tree has one exact value at each index, unless a divisor is 0. The nine methods only make nodes: nothing is rounded and nothing runs on the card here. That the stored result encloses the exact value is concluded by `evaluate` and `FusedKernel.run`. For X, `Ball.inv` returns a new real node "1/X" with the shape of X, and leaves X unchanged. *Test, `:365`:* X is not complex; for a complex X there is no result. That X could be 0 is not tested here. It shows later: the radius is then not finite. What callers use: the value is 1/X. Used by `:174, 179, 420, 425`, and directly in `orbit/suprema.py:137`, `orbit/torus.py:203`, `orbit/box.py:165, 573, 623, 979, 1140`, `orbit/defect_program.py:79, 80`, `adjoint/second_model.py:74`, `adjoint/adjoint_defect.py:279`, `adjoint/norms.py:83`.

## `Ball._const` (lines 369-370)

For an exact number c, a pair of fractions for the real and the imaginary part, it returns a node "constant c" without axes. The node counts as complex exactly if the imaginary part of c is not 0. Nothing is rounded here; the constant becomes a ball in `FusedKernel.__init__` (`:547-559`). It assumes that c is of the class `Exact`. *Callers `:379` and `:410`, both after `Exact.of` has returned a value that is not None.*

## `Ball.__add__` (lines 372-381)

It returns an expression with the value X + Y. Y may be a ball expression or an exact number; for any other type the method declines (*test, `:373-375`*). Python then asks the other operand; the polynomials of `orbit/polynomials.py:65` and `bounds/traced_modes.py:68` accept a ball, and for the rest Python raises an error. If Y is exactly 0, the result is X itself, the same object and not a copy. Otherwise it is a new node "sum", complex if one of the two is complex, with the common shape of both. Shapes that do not fit together raise an error (*test, `:92`*). The same method serves Y + X (`:383`). What callers use: the value is X + Y. Because X + 0 is the object X, writing later into the arrays of the sum also writes into X; see the third assumption of `evaluate`. Used in all expressions of balls. Expressions or their leaves are made in `orbit/box.py`, `orbit/defect_program.py`, `orbit/suprema.py`, `orbit/torus.py`, `orbit/polynomials.py`, `orbit/cell_grid.py`, `bounds/cell_polynomials.py`, `bounds/traced_modes.py`, `bounds/cylinder_jets.py`, `bounds/arb_tables.py`, `bounds/second_model_state.py`, `adjoint/adjoint_defect.py`, `adjoint/second_model.py`, `adjoint/norms.py`, `defect/projected.py`, `defect/defect.py`, `cells/`, `arith/backends.py` and in `arith/balls.py` itself. This list also holds for the methods that follow.

## `Ball.__sub__` (lines 385-388)

It returns an expression with the value X − Y, formed as X + (−Y). Other types of Y are declined as in `Ball.__add__` (*test, `:386`*). The number −Y is formed first, in the type that Y has. For a ball, a fraction, a Python number, an `Exact` and a double this is exact. It would be wrong for two kinds of NumPy integers: one without sign (−1 as an 8-bit number is 255), and the smallest one of a type with sign (−(−128) as an 8-bit number is −128). *Caller, by a text search:* the files listed under `Ball.__add__` subtract no NumPy integer of these kinds from a ball. Unsigned types occur there only as raw bytes (`cells/block_leaves.py:72, 635`, `cells/elimination.py:102`) and in comparisons (`defect/reader_check.py:98`). If Y is exactly 0, the result is X itself.

## `Ball.__rsub__` (lines 390-393)

It returns an expression with the value Y − X, formed as (−X) + Y, for an exact number Y on the left. Here Y is not negated, so the remark on unsigned integers does not apply. Other types are declined (*test, `:391`*). −X is a new node "minus", or the inner expression if X is itself such a node (`:349-350`).

## `Ball.__mul__` (lines 395-412)

It returns an expression with the value X·Y. The same method serves Y·X (`:414`). Other types are declined (*test, `:397`*). The cases, with c the exact number Y:
- c = 0: the result is the exact number 0, not a ball. The shape is lost, and X is no longer looked at. So nothing is said later about X, not even that it was defined.
- c = i·t with t real and not 0: the node "i times (X·t)", complex.
- c real and marked as literal: for 1 the object X itself; for −1 the node −X; for ±2^k with 2⁻²⁰⁰ < |c| < 2²⁰⁰ a node "scale by c" with c as a double, which is exact. A power of two outside this range gives no result (*test, `:408`*). Whether c is a power of two is decided with whole numbers (`:223-227`).
- every other c: a node "product" of X and the constant c.
- Y a ball: a node "product" of X and Y, complex if one of the two is complex, with the common shape.

In each case the exact value is X·Y. "Literal" changes only which node is made, not its value. What callers use: the value is X·Y; and a product may be an exact 0, on which `evaluate` does not exist. `arith/backends.py:224-225` handles this case before it multiplies.

## `Ball.__truediv__` (lines 416-420)

It returns an expression with the value X/Y. For an exact Y it is X·(1/Y) with the exact fraction 1/Y; for Y = 0 Python raises an error and there is no result. For a ball Y it is X·(1/Y) with `Ball.inv`; a complex Y gives no result (*test, `:365`*). Other types are declined (*test, `:418`*). A ball Y that contains 0 is not refused here. After evaluation the radius is then not finite. So a finite radius shows that the divisor was not 0.

## `Ball.__rtruediv__` (lines 422-425)

It returns an expression with the value Y/X for an exact number Y on the left, formed as (1/X)·Y. X must be real (*test, `:365`*). Other types of Y are declined (*test, `:423`*). For Y = 0 the result is the exact 0, by the first case of `Ball.__mul__`; then nothing is said about whether X was 0.

## `Ball.__pow__` (lines 427-433)

It returns an expression with the value Xⁿ for a whole number n ≥ 1. *Test, `:428`; for every other n there is no result, also for n = 0.* It uses n − 1 products: X·(X·(… ·(X·X))). For n = 1 the result is X itself. A sample of its use is `bounds/traced_modes.py:411`.

## `evaluate` (lines 455-492)

**Assumes.**
- *Encloses* and *small* are meant as in `Audit/Common/Words.md`, section 2.
- At each index, each leaf array encloses the number that the caller means. This contains that its low word is small. A missing low word or radius counts as 0. *Caller. The function has two call sites, `:303` and `:483`, itself. So the suppliers are the makers of the leaves and the places that evaluate a ball:* `arith/balls.py:287, 291, 295, 299, 307, 770, 803, 1074, 1075, 1102, 1103, 1160, 1162`; `arith/backends.py:229, 237, 256, 257, 261, 269, 273, 280, 313, 335, 342, 347`; `arith/front.py:461`; `cells/band_closing.py:33, 36, 455`; `cells/block_zero.py:229, 239, 242`; `cells/cell_form.py:903, 1500`; `cells/elimination.py:51, 65, 168, 169, 180, 196, 198, 212, 213, 224, 281, 288, 289, 292, 307, 314, 322, 323, 325, 326, 393, 418, 470, 472, 479, 519, 526, 532, 541, 542, 543`; `cells/suprema.py:79, 80, 111, 208, 209`; `count/geometry_stage.py:54`; `adjoint/second_model.py:125`; `defect/projected.py:336`; `orbit/box.py:398, 419, 479, 480, 508, 510, 782, 851, 860, 1074, 1075, 1120, 1142, 1145`; `orbit/cell_grid.py:297`; `orbit/suprema.py:230`; `orbit/torus.py:113`. *The cells also come through `arith/backends.py:229`; every view and every slice of a ball comes through `arith/balls.py:307`. At three places the maker supplies only |l| ≤ 2u|h|, because the radius is set to 0 after the words were made:* `cells/elimination.py:207, 230, 541-543`. *The same holds for the map at* `cells/block_leaves.py:429`, *which is made complex at* `arith/backends.py:237`. *None of these arrays enters an operation that needs small low words; see Why, "Pairs with radius 0". Three makers of leaves test the size of the low words themselves:* `:280`, `orbit/cell_grid.py:38`, `arith/backends.py:209`. *For the roots of unity see `FusedKernel.run`.*
- The arrays of the leaves are not written to between the building of an expression and its evaluation. The numbers are read only when the kernel runs. *Caller. Most callers build the expression in the line that evaluates it. No line tests it. All places that write into such arrays are gone through under Why, "Nothing is overwritten too early".*
- The expression has no symbol. *Test in effect:* with a symbol, `:644` looks up a name in None and Python raises an error.
- The common shape has at most three axes. *Test, `:636`.*
- Nothing is assumed about empty shapes. If an axis has length 0, zero blocks are asked for, the start should be refused, and the call stops (`FusedKernel.run`, conclusion 4). So nothing wrong is returned, but a caller with an empty expression gets no result.
- All kernels of one process that touch these arrays run on one stream, in order. *Specification (CUDA) and `:75-76`.* No file in `orbit/`, `bounds/`, `adjoint/`, `defect/`, `count/` makes a stream. The second stream of the cells (`cells/block_leaves.py:277`) only copies finished arrays to the host.
- The assumptions of `FusedKernel.__init__` and `FusedKernel.run`.

**Concludes.** Outputs: the returned list, and the change of the targets.
1. Each target that was not yet a leaf becomes a leaf, in place. Its operation and its arguments are replaced; its shape and its real or complex type stay. The three new arrays (high words, low words, radii) are fresh, without gaps, and have the shape of the target. A target that is already a leaf is not touched.
2. At each index the new ball encloses the exact value of the expression, and its low word is small.
3. If the radius at an index is finite, then at this index: no divisor was 0, so the exact value exists; and all radii of the leaves and constants that enter are finite. In particular, if P − I is evaluated and all radii are finite, then all radii of P are finite. A factor that was multiplied by an exact 0 does not enter; it has left the tree in `Ball.__mul__`.
4. A finite radius does not mean a finite high word. Whoever reads the high word must show that it is finite.
5. Every other expression that contains the target now sees a leaf that encloses the same exact value.
6. The returned list is empty in all calls of the program. It would hold the sums, but no call gives any.
7. The fault word is not changed. If the call fails, no target is changed, because the replacement (`:489-491`) comes last. So where a failure is caught (`cells/block_leaves.py:249, 304, 339, 378, 394`, and `adjoint/adjoint_defect.py:571` for lack of memory), the expression is as before.

Branches that no call takes:
- *Several targets, sums, and given buffers* (`sums`, `into`). `:303` gives one target and nothing else, `:483` is reached only with several shapes. With one target the common shape is its own shape, so `:481-483` and `:485` do not act. Whoever uses them later should know: with two targets of shapes (3,1) and (1,4) the function calls itself with the same two targets until Python stops it with an error; and with sums of a larger shape than the targets, the given buffers stay unfilled and no error is raised.
- *Placeholders* (`:458`, `:436-452`). They act only on a node named "lazy". No line of the program makes one.

**Computes.** At each index the value of the tree, with exact numbers at the leaves. In balls: each node is computed once with the function of `balls.cuh` for its operation, from the leaves up. Roundings happen only in those functions and in the conversion of the constants (`:553-558`). The switch `keep_low_parts` (`:45-48`) selects one of two versions of the scaling by a power of two. The conclusions hold for both.

**Why.** By `FusedKernel.run` with this one target and no sums. There the claim is an induction over the tree: each function of `balls.cuh` turns enclosing balls into an enclosing ball, and gives a finite radius only from finite radii.

*Pairs with radius 0.* `cells/elimination.py:207, 230, 541-543` store a pair as a ball with radius 0. For 541-543 the page of `arith/front.py` (`eliminate_front`) concludes |l| ≤ 2u|h|. For 207 and 230 the section of `form_below_ball` on the same page concludes it in the lower triangle, with u|h| on the diagonal; the numbers above the diagonal are not used. The bound u|h| is not known near 0: for 541-543 where |h| < 2⁻⁹⁶⁹, for 207 and 230 off the diagonal. By reading, these arrays go only to the following places, and none of them needs more:
- 207: the products `ar.mm` at 214 and 223. They are integer products or two-pass products, and for both |l| ≤ 2u|h| is enough. The one-pass way needs more than 2,000,000 columns. At 214 the matrix is square, so K would be as large, and for K ≥ 2048 `mm` takes the integer product (`arith/backends.py:289-297`). At 223 there are at most 4096 columns.
- 230: the target of `accumulate` (234). For the target the contract of `accumulate_kernel` (page `arith/kernels/balls.md`) asks only for the weaker sense, that is |l| ≤ 2u|h|, and only at the place of which something is claimed. So nothing is needed above the diagonal.
- 541-543: a test for zeros (`cells/block_leaves.py:419`); two batches of products (`cells/block_leaves.py:431`), which are always two-pass; one sum (`cells/elimination.py:322`) of two real terms, for which the same conclusion of `ball_add_RR` is enough. (In a sum of a real and a complex term the imaginary part is only copied, by `ball_add_CR`, so it would keep a low word that is not small. No call forms such a sum with one of these arrays.)

The maps at `cells/block_leaves.py:429` and `cells/block_zero.py:217` are host arrays without a test at the place. They enter two-pass products only, which test |l| ≤ 2u|h|. The one at 429 is made complex before (`arith/backends.py:237`): this copies the words and adds an imaginary part 0, so it needs no small low word, and for this one call conclusion 2 gives only the |l| ≤ 2u|h| that went in.

At `cells/elimination.py:290` a radius is set to 0 too. There the pair is the result of a sum, so |l| ≤ u|h| by conclusion 2 of `ball_add_RR`, whatever the radius is. All other balls in `cells/` come from the functions of `arith/backends.py`, from `evaluate`, from products, from `accumulate`, or from `rational_to_ball`, or they have low words 0; copies and cuts keep the three parts together. So their low words are small.

*Nothing is overwritten too early.* That the arrays of a leaf do not change between building and evaluating is a duty of the callers, supplied by reading only. Example of what would happen: Y = X + 1 is built, then X is overwritten, then Y is evaluated; Y shows the new X. A new line in the program can break this without a report. The writer of this page and a second reader went through all places that write into arrays of balls: `arith/backends.py:262-263, 343-344`, `arith/balls.py:884, 1177-1180, 1190`, `arith/front.py:465-466, 479`, `cells/band_closing.py:474-475`, `cells/block_zero.py:207-208, 229-230, 239-240`, `cells/cell_form.py:1503-1514`, `cells/elimination.py:28, 108, 180-181, 224-225, 229, 325-326, 418-419, 541-543`, `orbit/box.py:379, 799, 800`, `orbit/suprema.py:198-199`, `orbit/torus.py:104-105`. Each is of one of three kinds.
- The array is new, or it is a buffer or a copy that belongs only to this step, and no expression that still waits refers to it.
- The write is made by `accumulate` or `add_into`. They evaluate X and the old part first. Expressions kept over several lines, for example at `cells/cell_form.py:541-555`, have other matrices as leaves.
- The old numbers are not used any more (`cells/elimination.py:108, 229, 325-326, 541-543`, `orbit/box.py:800`).

*The list from scripts over the syntax tree* (30 December 2026). A write can do this harm only to an expression that is built and not yet evaluated at the moment of the write.

*Expressions that stay unevaluated after their statement,* in `cells/`, the only folder whose certified code calls the `accumulate` and `add_into` of balls (by reading). The other folders were not searched for such expressions; their writes are of the kinds 2, 4 and 5 below.
- `cells/cell_form.py:195-197`: two scaled views, added and evaluated at :197. Nothing writes between.
- `cells/cell_form.py:548-555`: the two forms, evaluated at :554-555. Between stand views only.
- `cells/cell_form.py:1173-1179`: the sum of the port products, evaluated at :1179 (`merge_columns` can hand it back as it is). Between: `port_cols_w`, `ar.mm` and `merge_columns`, which writes into a new array only.
- `cells/cell_geometry.py:779-798`: y, evaluated at :798. Between stand `mm`, `hm`, `view`, `on_r`, `on_z`, which write into no array that exists.

For the balls that `accumulate` and `add_into` change (F, F_j, C, C₁, C₂, W, M, X, X_s, X_v, `merged`, `port_block`) a script listed each use of the name in ball arithmetic. By reading, each such use is evaluated in its own statement, or belongs to another variable of the same name, or to the version without balls.

*The writes.* A second script follows the values read from `args`, `hi`, `lo`, `rad`, `parts()` and the arrays given to a ball constructor, through assignments, views, containers, arguments and returns, and lists the writes that reach them (63 places). The writes made by kernels are added by hand. Sorted:
1. *Not into an array of balls:* lists and dictionaries, the structure of pointers at `arith/balls.py:647-665`, program text, the folder of built kernels.
2. *A new array or a private copy of this step:* `arith/backends.py:263`; `arith/balls.py:884, 1190`; `cells/block_zero.py:207-208, 230, 240` (new at :206, :222, :233) and the sums of block 0 (:194 and the scaled sum, into arrays made at :447); `cells/elimination.py:28` when called at :168 and :307, :181, :225, :419; `cells/band_closing.py:474-475`; `cells/cell_form.py:1507-1514` (the new F and F_j); `orbit/box.py:379, 511, 523`, `orbit/torus.py:105`, `orbit/suprema.py:198`, `orbit/defect_program.py:387`; `cells/elimination.py:488` (the result of `gram_lower_bound`); the raw arrays of `elimination/block.py:63, 72`, a folder that makes no ball.
3. *`accumulate` and `add_into`,* which change S on purpose: `arith/balls.py:1177` (kernel), `arith/backends.py:344`.
4. *Old numbers given up:* `form_below_ball` writes into the ball that it gets (`arith/front.py:465-466, 479`; after `cells/elimination.py:197, 394, 533` and `cells/block_zero.py:243` the old numbers are not read); `eliminate_front` writes into the pair that it gets; `cells/elimination.py:229, 238, 315, 325-326, 541-543`; `cells/elimination.py:248` (a kernel changes the diagonal of cuts of F; the ball W made of them is not used again); `cells/elimination.py:108` clears the memory of the strips of an earlier call (assumption of `zero_strips`).
5. *Kernels that make their results* (`FusedKernel.run`, `band_apply`, the products): new arrays, or buffers given for this step (`orbit/box.py:799`).

The in-place methods of PyTorch (name ending in `_`) in `arith/`, `cells/`, `orbit/`, `bounds/`, `adjoint/`, `defect/`, `count/` that the second script did not reach write fault words, counters, work buffers and new sums. The scripts follow names. They are a check of the list, not a proof that no write is missing.

**Used by.** `Ball.evaluate` (`:303`), and itself (`:483`, never reached).

**Open.** Nothing.

## `FusedKernel.__init__` (lines 514-624)

One contract covers this method, `FusedKernel.run`, `_kernel_text` and the kernel `fused`. It is stated at `FusedKernel.run`. This section says what the constructor adds: from the trees it makes a program text, a list of leaves and a table of constants.

**Assumes.**
- The sums are real. *Test, `:515`.*
- Each node carries one of the eleven names of operations (`:21-33`). *Test in effect: another name raises an error at `:563`.*
- Two leaves with the same three addresses, the same shape and the same strides have the same type, real or complex. The key at `:532-533` does not contain the type. *Caller: by reading, see Why, "Real or complex is not in the key".*
- Two symbols with the same name have the same type and mean the same array. The key at `:529` is the name alone. *Caller; the makers of symbols are* `orbit/suprema.py:134`, `orbit/defect_program.py:59, 63`, `orbit/box.py:287-289`, `orbit/torus.py:39, 72`, `bounds/cylinder_jets.py:18`, `bounds/traced_modes.py:373, 391`, `adjoint/second_model.py:71-73`, and `:337`, which adds the axis to the name. In each file one name goes with one type. The two programs at `orbit/torus.py:46, 48` use the name "a" with two types, but they are two kernels.
- The real and imaginary part of a constant are smaller than 2¹⁰²⁴. *Test in effect: otherwise the conversion raises an error (`:553, 555`).*
- The compiler translates the text as written, without joining or reordering operations. *Specification, with the option `-fmad=false` at `arith/build.py:23`. That the library belongs to this text and that no other option was in force: contract of `compile_source`, `Audit/arith/build.md`. If the compiler fails, `arith/build.py:105` raises an error.*
- The switch `keep_low_parts` (`:45-48`) is read when the text is compiled (`:51-53, 67`). It is part of the key under which the compiled program is kept. So a kernel keeps the version that was valid when it was made. Both versions are right.

**Concludes.** Outputs: the fields of the new object. The trees are not changed.
1. `leaves` lists each different leaf and symbol once, a leaf as a ball with its arrays, a symbol by its name. `symbols` lists the names. The arrays stay alive as long as the kernel does.
2. The compiled program, given the arrays in the order of `leaves` and an index, computes for target j a ball T_j. T_j comes from the tree of target j by replacing each operation with its function in `balls.cuh`. In a sum or a product the two arguments may be exchanged. Equal subtrees are computed once. The same holds for each sum.
3. The table of constants in `args` holds for each constant c a ball that encloses c. For a real c it is `rational_to_ball(c)`. For a complex c the radius bounds the modulus of the error of both parts together.
4. `out_complex`, `n_sums` and `sum_shapes` are the types of the targets, the number of the sums and their shapes.
5. `_launch` starts the program. The table of arguments has the size that the compiled program expects. *Test, `:623`.* All its entries are words of 8 bytes in the same order, and the counts come from the same numbers (`:593-596`), so the places agree too.

The pointers, strides, output places and lengths in `args` are not yet set. `FusedKernel.run` sets all of them in each call. Both branches of each case are covered: leaf, symbol, literal constant, other constant, real and complex.

**Computes.** The text has one line for each different subexpression. The key of a line is, for an operation, the text of the operation with the names of its arguments; for a literal constant its value; for another constant the object itself; for a leaf or symbol as above. For a complex constant with radii r₁, r₂ of its two parts the radius is the next double above RN(r₁+r₂). The factor of a scaling is written as an exact hexadecimal number (`:560`).

**Why.** Equal keys give equal exact values: by induction, equal text means the same operation on arguments with equal values; sums and products do not depend on the order. A complex constant: the error is at most √(r₁²+r₂²) ≤ r₁+r₂, and the next double above RN(y) is ≥ y. A wrong type of an inner node cannot pass, since the C++ types of real and complex balls differ and the compiler stops. Only the loads escape this check.

*Real or complex is not in the key.* This is a duty of the callers, supplied by reading only. Smallest example: a complex number z in an array without axes, and its real part as a second leaf. Both have the same address, no shape and no strides. In z + Re z the kernel takes z for both and gives 2z with radius 0. For z = i this is 2i instead of i. Strides of 0 allow the same. The addresses of low words and radii are in the key too. So the two leaves must also share these, or both lack them. The writer and a second reader searched for all places that make a real array from a complex one, or a complex one from a real one, and feed it to a ball. At `cells/elimination.py:321` the formula has real leaves only. At `orbit/box.py:116`, `defect/projected.py:317`, `arith/backends.py:276` the array goes only into an `IntegerOperand`, not into a formula. In the other direction, `arith/backends.py:284` makes the arrays of a result, and `cells/elimination.py:117` cuts separate pieces of memory. All other such arrays are never put into a ball. So the certified run cannot reach it. One more entry in the key would make it safe for later changes too.

**Used by.** `arith/balls.py:487`; `orbit/torus.py:46, 48, 209`; `orbit/box.py:184, 188, 290, 602, 608, 627, 990`; `orbit/defect_program.py:227`; `orbit/suprema.py:146`; `bounds/cell_polynomials.py:133`; `adjoint/adjoint_defect.py:158`; `adjoint/second_model.py:77`.

**Open.** Nothing.

## `FusedKernel.run` (lines 634-674)

This section has the joint contract of the constructor, this method, `_kernel_text` and `fused`.

**Assumes.**
- The object was made by `FusedKernel.__init__`, under the assumptions there.
- At each index each leaf, and each ball bound to a symbol, encloses the number that the caller means, with a small low word (both words as defined at `evaluate`). *Caller: all calls under "Used by".* The roots of unity bound at `orbit/torus.py:66` are made at `orbit/torus.py:31` by `arb_to_ball`: h is the double nearest to the Arb midpoint and l the rest, so |l| ≤ u|h|. *Specification: `Assumptions.md`, section 8, L3; source of python-flint 0.9.0.*
- `bind` gives a ball for each symbol. *Test in effect: a missing name raises an error (`:644`).* The ball has a low word and a radius. *Test, `:645`.* It is already evaluated. *Test in effect: an operation has 1, 2 or 5 arguments, so taking it apart into three at `:644` raises an error.*
- The bound ball has the type of the symbol, real or complex. No line tests this. *Caller. All calls with `bind` were compared once.* Complex symbols get complex balls. At `orbit/torus.py:66` these are roots of unity. At `orbit/box.py:420, 1095` and `adjoint/second_model.py:138` they are outputs of kernels that were made complex at `orbit/defect_program.py:227` or `adjoint/adjoint_defect.py:158`. At `orbit/defect_program.py:405` and `bounds/cell_polynomials.py:186` they are results of `band_apply` for complex coefficients (`orbit/defect_program.py:380`, `bounds/second_model_state.py:112`). All other symbols are real, and they get weights, nodes, or products of operands that were read as real numbers.
- The shape of the run has at most three axes. *Test, `:636`.* Each leaf and each bound ball can be extended to this shape by repeating it along axes of length 1. *Test in effect: otherwise `expand` raises an error (`:650`).*
- If sums are asked for, the caller means the sum over all indices of the shape of the run. Without `bind` their shapes are tested to be equal to it (`:636`); with `bind` nothing is tested. *Caller: `orbit/box.py:420, 464, 481, 763, 1067, 1076, 1095`, `defect/projected.py:333`.*
- Buffers given by `into` have the type of the output, have no gaps, and overlap no input and not each other. Only the shape is tested, by `view` at `:659`. *Caller: only `orbit/box.py:799`.* There the buffers are zeros of real type, made at `orbit/box.py:776-781` by the function at `orbit/box.py:730-731`; one row and component of the first, one component of the second and third. The outputs of this kernel are real (`orbit/box.py:627`). The inputs are other arrays.
- All arrays lie on one card and stay allocated until the kernel has read them. *Specification: `Assumptions.md`, section 8, N1; the work runs on the current stream, `:672`.*
- Exchange between threads, and launch with a copy of the arguments, are as in the CUDA documents. *Specification.*

**Concludes.** Outputs: a list of triples of arrays, one for each target; a list of objects `SumEnclosure`, one for each sum; the changed table `args`; the buffers, if given.
1. For target j and each index e of the run, the three arrays hold at e a ball that encloses the exact value of the expression at e. Its low word is small. Every place is written, once. The arrays have the shape of the run and no gaps; the type is complex exactly if the target is.
2. If the radius at e is finite, then no divisor was 0 at e, and all radii that enter are finite.
   If the last operation of target j is a product of two balls, a product with a constant, or a scaling by a power of two, its radius at e is not finite or ≥ 2⁻¹⁰⁰⁰. (`product_radius` and `ball_scale2` add 2⁻¹⁰⁰⁰ and round upwards, page `arith/kernels/balls.md`.) The same holds if after it come only sums and operations that keep the radius (`neg`, `conj`, `real`, `imag`, `times_i`, `to_complex`): the radius of a sum is at least that of each operand, so one operand with this property is enough. In the same way it holds at e for a target that is only a symbol, or that is made from a symbol by such sums and operations, if the ball bound to this symbol has at e a radius that is not finite or ≥ 2⁻¹⁰⁰⁰. Results of `band_apply` are such balls (its conclusion 4). A product with one of the literal numbers 1, −1, i, −i is not such an operation, see `Ball.__mul__`. `orbit/suprema.py:239` and `upper_end` in `orbit/box.py` use this; their targets end with `real` (`orbit/suprema.py:143-147`, `orbit/box.py:580-581`). `amplitudes` in `adjoint/adjoint_defect.py` (`:223-225`) uses it too: its targets end with `to_complex` (`:158` there), and its slots are sums of terms made from results of `band_apply` (page of that file, `amplitudes`).
3. For sum j there are 4·g rows (h, l, r), where g = min(528, ⌈n/128⌉) and n is the number of indices. There are real numbers X₁, …, X_4g with X₁ + … + X_4g equal to the exact sum over all n indices, such that row k encloses X_k. So if all rows are finite, the exact sum differs from the sum of all h and l by at most the sum of all r. There are at most 2112 rows.

**In Lean** (`Audit/Common/TorusKernel.lean`). `torusKernel_contract`: for conj(a·c)·m of `orbit/torus.py`, computed as `BallExpr.eval` with a and c in either order, the result encloses the value and has small low words (`orbit.torus.KernelContract`). `floor_eval`: a formula that ends in a product or a scaling, up to sums and copies, has a radius that is not finite or ≥ 2⁻¹⁰⁰⁰, if its leaves have this property. `sumRows_encloses`, `sumRows_error`: conclusion 3, for a model of the sums in the blocks. Not proved: that the compiled kernel of `fused` computes `BallExpr.eval` and these sums.
4. If n = 0, zero blocks are asked for. The start is expected to be refused; then the test at `:673` stops and there is no result. (The start function asks for the last error directly after its one start, so it sees a refusal: `Assumptions.md`, section 8, N2. An error left by earlier work would also stop the call here, which does no harm. That a later start that succeeds keeps an earlier error stands there too; nothing on this page needs it, because each start function makes one start and is tested at once.) If it reported none, the arrays would be empty and a sum would have no rows, which is right too.
5. The fault word is not changed. If the call fails, nothing of it is used: the next call sets all pointers, strides and lengths anew.

Whoever uses the rows of a sum must test that they are finite. `orbit/torus.py:152` does. The method `enclosure` of `SumEnclosure` would do it too, but no line calls it.

All branches are covered: with and without `bind`, `into`, sums, targets; leaves with and without low word and radius. A kernel without any leaf uses the current card (`:654-655`).

**Computes.** Exact: the values of the trees and their sums. In balls: at each index the lines of the text. The sum in thread x of block b starts with (0, 0, 0) and adds the balls of its indices one after the other; then the 32 threads of a group join their balls in five steps. Every addition is `ball_add`.

**Why.** Constants and leaves enclose. Each function of `balls.cuh` keeps this, so by induction every line of the text encloses its exact value. By `fused` each index is treated once, and each index goes into exactly one row. The element that is read is ix·s₀ + iy·s₁ + iz·s₂ with the strides of the extended high words; low words and radii have the same layout (*test in `Ball.leaf`, `:259-265`*).

**Used by.** `arith/balls.py:488`; `orbit/torus.py:66`; `orbit/box.py:370, 420, 464, 481, 752, 763, 799, 1067, 1076, 1095`; `orbit/defect_program.py:405`; `orbit/suprema.py:237`; `bounds/cell_polynomials.py:186`; `adjoint/second_model.py:138`; `defect/projected.py:333`. The rows of the sums are read by `orbit/torus.py:140-169`, called at `orbit/box.py:926, 940` and `defect/projected.py:608`.

**Open.** Nothing.

## `_kernel_text` (lines 677-720)

**Assumes.** The lines use only names that the text declares: the table `p` of arguments, the running number `e`, the three indices, the sums `acc0`, `acc1`, …, the functions of `balls.cuh`, and names that an earlier line has made. *Caller: `:596`, the only one; the lines are made at `:583, 588, 591`.* The four counts are at least as large as the places the lines use. *Caller, `:593-596`.* An unknown name would stop the compiler (`arith/build.py:105`).

**Concludes.** The output is a text; nothing is changed. The text has, in this order: the type of the table of arguments, with the given counts; the kernel `fused`, whose loop contains exactly the given lines in the given order; a function that starts `fused` with a given number of blocks of 128 threads on a given stream and returns the error state of CUDA; and a function that returns the size of the table. For each of the `n_sums` sums the kernel has one ball that starts with (0, 0, 0), and the joining of the threads after the loop. With `n_sums` = 0 both are missing. Both cases are covered.

**Computes.** Nothing numerical. It puts the counts and the lines into a fixed text.

**Why.** By reading the text.

**Used by.** `FusedKernel.__init__` (`:596`).

**Open.** Nothing.

## `fused` (lines 702-711)

This is the CUDA kernel inside the text of `_kernel_text`.

**Assumes.**
- The pointers, strides and lengths describe the arrays: the element of leaf i at (ix, iy, iz) is number ix·s_i0 + iy·s_i1 + iz·s_i2, for complex arrays counted in pairs. *Caller, `:646-653`.* A null pointer for low words or radii is read as 0 (`arith/kernels/balls.cuh:232-233, 242-249`).
- n = n₀·len1·len2 with len1, len2 ≥ 1 for n > 0. *Caller, `:638-639, 671`.*
- The number of blocks is g ≥ 1. *Caller, `:640`; for g = 0, that is n = 0, see `FusedKernel.run`.* A block has 128 threads (*text, `:715`*).
- For each sum there is room for 4·g rows of three doubles. *Caller, `:669`.*
- Output arrays overlap no input. *Caller: new arrays, `:662-664`, or `into`, see `FusedKernel.run`.*
- The exchange of a thread with its partner inside a group of 32 is as in the CUDA documents. *Specification.* All 128 threads reach it, because no thread leaves the kernel early.

**Concludes.** Outputs: the arrays of the targets and the rows of the sums.
1. For each e with 0 ≤ e < n exactly one thread runs the lines, once, with e = (ix·len1 + iy)·len2 + iz, 0 ≤ iy < len1, 0 ≤ iz < len2. It writes the balls of the targets at place e. No other place is written.
2. Row 4b + w of sum j (block b, group w = 0, …, 3) encloses the exact sum over the indices of the 32 threads of this group. Every index belongs to exactly one row. All 4·g rows are written; a group without indices writes (0, 0, 0) or a ball that encloses 0.

**Computes.** Thread x of block b takes e = 128·b + x, then steps of 128·g while e < n. After the loop, for m = 16, 8, 4, 2, 1, each thread adds to its ball that of the thread whose number in the group differs in the bit m. Thread 0 of each group writes the row.

**Why.** *Each index once.* Every whole number e ≥ 0 is 128·g·j + 128·b + x in exactly one way with 0 ≤ x < 128, 0 ≤ b < g, j ≥ 0. *Joining.* After the step m = 2^s a thread holds the sum over the threads of its group that agree with it in the lowest s bits. After m = 1 this is the whole group. In each step the two parts have no thread in common. Each addition encloses by the contract of `ball_add`.

**Used by.** The start function in the same text (`:715`), called at `:672`.

**Open.** Nothing.

## `BandTable.__init__` (lines 732-742)

A band table stores, for several functions t and several nodes i, a short row of numbers T_{t,k,i}, k = 0, …, d−1. They belong to the coefficients number start_i + k. The makers mean that all other functions of the basis vanish at this node. The constructor stores the table and tests its form.

**Assumes.**
- hi and lo are arrays with the axes (t, k, i). *Test, `:739`: three axes; and `:261` in `Ball.leaf`: same shape.*
- All hi are finite, and |lo| ≤ RN(2⁻⁵³·|hi|). *Test, `:278-283` in `Ball.from_data`; "not a number" fails it.* So |lo| ≤ u|hi| whenever |hi| ≥ 2⁻⁹⁶⁹ or hi = 0, and always |lo| ≤ 2u|hi| and |lo| ≤ u|hi| + 2⁻¹⁰⁷⁵.
- lo is given, and the numbers are real. *Test, `:740`.*
- 0 ≤ kappa < 2⁻⁶⁰, 0 ≤ eta < 10¹⁰⁰, and all start_i ≥ 0. *Test, `:739-740`; "not a number" fails each comparison.*
- start has one entry for each node i. *Caller; not tested.* `bounds/arb_tables.py:40`: one entry for each row of the table, by `bounds/traced_modes.py:340`. `bounds/traced_modes.py:354`: hi, lo and start are cut with the same range of nodes.
- *Accuracy.* The exact numbers satisfy |T − hi − lo| ≤ kappa·|hi| + η₀ for one number η₀ ≥ 0 with (1+2u)·η₀ ≤ eta·(1+2⁻⁵⁰), the right side rounded to nearest. If some entry has |lo| > u|hi|, the right side exceeds the left by at least 2⁻¹⁰⁷⁵. The constructor cannot test this. *Caller: conclusion 3 of `band_table` on the page of `bounds/arb_tables.py`; for the two places without this constructor (see Used by), conclusion 2 on the tables on the page of `orbit/cell_grid.py`.* `bounds/traced_modes.py:354` cuts out a part of such a table and keeps both numbers, so the inequality stays true.

**Concludes.** Outputs: the fields. After a call that returns:
1. `hi`, `lo` are arrays on the card without gaps, with the stored values. `ball` is the ball made of them, without radius. `start` holds the same numbers as 32-bit integers, `first` is their minimum, `kappa` and `eta` are as given, `device` too.
2. `stop` = max start_i + d, so all numbers start_i + k are ≥ 0 and < `stop`.
3. All tested relations above hold.

There is one branch only. An empty `start` gives no result, since its minimum does not exist.

**Computes.** `first` and `stop` in whole numbers. Nothing is rounded.

**Why.** By reading.

**Used by.** `bounds/arb_tables.py:40`, `bounds/traced_modes.py:354`, and `:746` in the method `sub`, which no line calls. Two places make the object without this constructor: `orbit/cell_grid.py:186, 199`. They do not get the tests. What supplies the same facts there: finite hi and small lo by the test at `orbit/cell_grid.py:35-41`; start is 0 (`orbit/cell_grid.py:189`); kappa is the constant 2⁻¹⁰⁴ (`orbit/polynomials.py:24`); `stop` is d (`orbit/cell_grid.py:194`); eta (`orbit/cell_grid.py:192-193`) is not tested to be finite, but if it is not, no radius of `band_apply` is finite and nothing is claimed; the arrays have no gaps (`orbit/cell_grid.py:42, 200-201`). The fields `first`, `ball` and `device` are missing there, and `band_apply` does not read them.

**Open.** Nothing.

## `band_apply` (lines 767-790)

It multiplies a band table with a matrix of coefficients: basis functions at nodes, times coefficients, gives values at nodes.

**Assumes.**
- `table` satisfies the conclusions and the accuracy of `BandTable.__init__`. *Caller: the constructor, or `orbit/cell_grid.py:173-205`; see there.*
- The coefficients are a ball matrix that encloses the exact matrix c, and the low words are small (defined at `evaluate`). A missing low word or radius counts as 0. *Caller.* `bounds/cell_polynomials.py:180` and `orbit/defect_program.py:388`: stored doubles, exact. `bounds/cell_polynomials.py:183` and `orbit/defect_program.py:391`: results of the first call.
- The matrix has two axes; all rows start_i + k lie inside the axis of the sum; d ≤ 4095; kappa < 2⁻⁶⁰. *Test, `:772-773`.* start_i ≥ 0: *`BandTable.__init__`, or 0 by `orbit/cell_grid.py:189`.*
- The numbers start_i + k are formed with 32 bits (`arith/kernels/balls.cuh:304`), so they must be below 2³¹. *For the tables of `orbit/cell_grid.py`:* start is 0 and d < 4096, so they are below 4096. *Caller, for the tables of `bounds/traced_modes.py:354`:* they count the spline functions of one variable that meet a tile. No line tests the number. That it is far below 2³¹ is counted on the page of `bounds/traced_modes.py`, section `TileGrid.coefficient_block`.
- The coefficients that lie inside the matrix but outside the band do not matter to the caller. *Caller:* only the rows start_i, …, start_i + d − 1 are used.
- The number of blocks fits the launch. *Memory:* 2³¹ blocks of 128 results would need 2³⁸ radii of 8 bytes, 2⁴¹ bytes, about 2.2 terabytes.
- `axis` is 0 or 1. *Caller: the four calls give 1, 0, 0, 0.*
- Rounded operations and the compiler as standing. *Specification.*

**Concludes.** Outputs: a list of balls, one for each function t of the table; and `coeffs`, which is evaluated and so becomes a leaf with the same exact value. The table is not changed. The fault word is not changed.
1. Ball number t is a matrix of shape (nodes, other) for `axis` = 0 and (other, nodes) for `axis` = 1. Its entry for node i and other index j encloses

   Z = Σ_{k=0}^{d−1} T_{t,k,i} · c_{start_i+k, j}

   (for `axis` = 1 the two indices of c are exchanged). It is complex exactly if the coefficients are.
2. If the radius is finite, each low word belonging to a finite high word satisfies |l| ≤ u|h|; and all radii and all high words of the coefficients used are finite.
3. If there are no nodes or no other indices, zero blocks are asked for. Either the launch reports an error and `:789` stops, or the results are empty arrays.
4. Every radius, in every entry of every ball, is ≥ 2⁻¹⁰⁰⁰ or not finite (+∞ or "not a number"), also where all coefficients used are 0. `amplitudes` (`adjoint/adjoint_defect.py:223-225`) uses this, through `orbit/defect_program.py:391, 405`.

Both axes, and real and complex coefficients, are covered.

**Computes.** For each part of the result a running pair (g, g') starts at 0 and takes the d products, each with high and low words (`pair_fma_unnormalised`); at the end it is normalised without error. With th the high word of the table and |c| = |Re h|+|Im h| of a coefficient, rounded upwards, the kernel sums upwards
- mags = Σ |th|·|c|, rads = Σ |th|·r_c, size = Σ (|c| + r_c),

and the radius is, rounded upwards at each step,

mags·c₁ + rads·c₂ + size·c₃ + 2⁻¹⁰⁰⁰, where
- c₁ = RN(RN((9 + 4d + d(d+1)/2)·2⁻¹⁰⁶ + kappa)·(1+2⁻³⁹)). The first factor is exact, as the whole number is below 2²⁴.
- c₂ = 1 + 2⁻⁵¹, exact.
- c₃ = RN(eta·(1+2⁻⁵⁰)).

**Why.** This is the contract of `band_kernel` (page `arith/kernels/balls.md`), one entry of the output for each thread. Its assumptions hold: the sizes by the tests at `:772-773`; the constant `c_rel` = c₁ by the computation at the end of that section, X = 9 + 4d + d(d+1)/2; `c_rad` = c₂ = 1 + 4u; `eta` = c₃ ≥ (1+2u)η₀ + e* by the accuracy of the table, where e* = 2⁻¹⁰⁷⁵ if some |lo| > u|hi|, and 0 otherwise. The output arrays are new (`:777-779`). The strides belong to the axis of the sum and to the other axis (`:785`), and the order of the output fits the shapes at `:776`. If `mags`, `rads` or `size` is not finite, the radius is not finite, because 0·∞ is not a number. *Conclusion 4:* the innermost step is RU(size·c₃ + 2⁻¹⁰⁰⁰) (`arith/kernels/balls.cuh:319`). All other numbers in the formula are ≥ 0, +∞ or not a number, and rounding upwards never goes below the exact value. ∎

**In Lean.** `band_apply.contract` (`arith/balls.lean`) is the three constants. `band_apply_run` (`arith/band_apply_run.lean`) is the call: the test of the sizes, the arrays in one memory without overlaps, `band_kernel`, the balls read back; `band_apply_run.contract` concludes the enclosure, the normal words and the floor 2⁻¹⁰⁰⁰ for complex coefficients and both axes, under the accuracy of the table. Not in Lean: real coefficients, the report of an error at the start of the kernel.

**Used by.** `bounds/cell_polynomials.py:180` (axis 1), `bounds/cell_polynomials.py:183` (axis 0); `orbit/defect_program.py:388, 391` (axis 0).

**Open.** Nothing.

## `IntegerOperand.__init__` (lines 802-816)

It prepares a matrix of balls for a product in exact integers. Each row becomes a row of integers with one power of two, and the radii of the row are replaced by one number.

**Assumes.**
- `ball` is a ball matrix that encloses the exact matrix A. *Caller: all calls below.* Here only |x − (h+l)| ≤ r is used; the size of the low word does not matter, since the integers are made from both words.
- It has two axes. *Test, `:805`.*
- `bits` lies between 24 and 124, and `residue_plan` fits the type of the matrix and its number of rows. *Test, `arith/residue_product.py:373-374`.*
- The elements of a row lie next to each other, and the low words are laid out like the high words. *Test, `arith/residue_product.py:338-345`, called at `arith/residue_product.py:370`, and for the radii at `arith/residue_product.py:350`.*
- The matrix has at least one row and one column. *Caller.* Otherwise the start is refused and the tests at `arith/residue_product.py:392, 402` stop the call (page there, `to_integers`). `arith/backends.py:265` treats rows of length 0 before.
- A row has fewer than 2³¹ numbers. *Memory; see `row_norms` and `to_integers` on the page of `arith/residue_product.py`.*
- After the call and before the product is used, someone reads the fault word. *Caller.* The kernels only set bits; this function does not read them. The readers: `orbit/torus.py:145` (all sums of `orbit/box.py` and `defect/projected.py`), `orbit/box.py:1187`, `orbit/suprema.py:246`, `cells/elimination.py:203, 249`, `cells/block_leaves.py:377, 435`, `cells/block_zero.py:423, 476`, `cells/suprema.py:249, 268`, `count/geometry_stage.py:61`. The page of each caller must name its reader.
- No bit can be lost between the setting and the reading. *Specification (`Audit/Common/Assumptions.md`, section 3) and reading: in the cells and in `orbit/`, `defect/`, `count/` all kernels that write the word run on one stream; the second stream at `cells/block_leaves.py:277` only copies.*
- The arrays of `ball` are not overwritten before a product by `ball_product_sharp` is formed, because that function reads them again (`:870-871`). *Caller: at `arith/backends.py:269, 280` the operands are made in the same expression. At `arith/backends.py:259` the right operand is made before a loop; until its last use at 261 only the new array of the result is written (263).*

**Concludes.** Outputs: the fields `ball`, `real`, `ints`, `rad_norms`; `ball` itself, which becomes a leaf with the same exact value; and possibly bits 1 and 4 of the fault word. Let (h+l) be the stored matrix and R the radii. With `real` = True and a complex matrix, a row of K complex numbers is read as a row of 2K real numbers; otherwise the rows are as stored. If this call sets no bit of the fault word:
1. All high and low words are finite. `ints` holds, for each row i, an exponent s_i and integers N_i with

   ‖2^(−s_i)·N_i − (h+l)_i‖ ≤ rest_i, ‖N_i‖ ≤ int_norm_i ≤ 2^bits, ‖ |h_i|+|l_i| ‖ ≤ norm_i

   in the Euclidean norm of the row. The integers are kept as remainders modulo the numbers of the plan. This is the contract of `to_integers`.
2. `rad_norms`_i is ≥ ‖R_i‖, or it is not finite. Without radii it is 0.
3. So ‖2^(−s_i)·N_i − A_i‖ ≤ rest_i + `rad_norms`_i whenever the right side is finite.
4. `ball` is the given object, `real` the given option.

Bit 1 is set if norm_i < 10¹⁰⁵ fails, also for a norm that is not a number. Bit 4 is set if |s_i| > 480 or if int_norm_i ≤ 2^bits fails. If a bit is set, nothing is claimed about `ints`. If the call fails with an error, there is no object; bits set before stay in the word and can only lead to a later stop.

Both values of `real`, real and complex matrices, and missing low words or radii are covered. `real` = True with a real matrix changes nothing but the field `real`, which `ball_product_sharp` tests (`:866`).

**Computes.** Exact object: row norms. norm_i = RU of the root of the sum of (|h|+|l|)², `rad_norms`_i = RU of the root of the sum of R², all steps upwards. With `real` = True the radii stay one for each complex number. The norm of the row of errors is the same in both readings, because |z|² = (Re z)² + (Im z)². The norm of the radii is computed with `range_check` = False: its own fault word is thrown away (`arith/residue_product.py:354-357`). This is harmless, because a radius norm that is too large or not a number goes into the radius of the product and makes it large or not finite.

**Why.** 1 is the contract of `to_integers`. Read as real numbers, a row has the same entries and the same Euclidean norm. 2 is the contract of `row_norms`. For 3 let the right side be finite. Then all radii of row i are finite, and the words are finite by 1. So |A_ik − (h+l)_ik| ≤ R_ik for each k, and ‖A_i − (h+l)_i‖ ≤ ‖R_i‖ ≤ `rad_norms`_i. The triangle inequality with 1 gives 3. ∎

**Used by.** `arith/backends.py:245` (its results are used at `arith/backends.py:259, 261, 269, 280`); `orbit/torus.py:106, 111`; `orbit/suprema.py:215, 228`; `orbit/box.py:118, 479, 1074`; `defect/projected.py:320, 336`. `real` = True is given at `orbit/torus.py:106, 111` and `orbit/suprema.py:215, 228`.

**Open.** Nothing.

## `_column` (lines 823-824)

A vector v of n doubles becomes the n×1 ball matrix with high words v. It has no low part and no radius; both then count as 0. The entries are v_i, exactly; nothing is copied or rounded, and infinity stays infinity. Used by `ball_product` (line 841) and `ball_product_sharp` (lines 885, 887) for the row factors of an error bound. They use that entry (i, 1) is v_i and that it is combined with every column j. No assumption is needed: a bound that is not finite makes the final radius not finite.

## `_row` (lines 827-828)

The same for a 1×n matrix: entry (1, j) is v_j, exactly. Used in the same lines (841, 885, 887) for the column factors.

## `ball_product` (lines 831-842)

**Assumes.** a and b are operands made by `IntegerOperand`, from ball matrices with rows a_i and b_j. Write â_i, b̂_j for the rows of stored middles h+l, and K for the length of the rows.
- The two ball matrices enclose A and B, and `IntegerOperand` has given its conclusions for both. The size of the low words does not matter here. *Caller:*
  - `orbit/torus.py:113`: Fourier coefficients (results of a kernel) and the matrix of `torus_matrix`, both read as real rows of length 2K;
  - `orbit/suprema.py:230`: the same;
  - `orbit/box.py:479, 1074`: results of a kernel and the matrix of `row_operator`; not reached, because both passes give no `rows` (`defect/defect.py:432, 437-438`);
  - `defect/projected.py:336`: results of a kernel and a matrix made at lines 314-320 there;
  - `arith/backends.py:242`: only with the switch `sharp` off, that is for the two backends made at `cells/elimination.py:464-467` and used at 470 and 479 there, in `FrequencyForm.block`.
- Both rows have the same true length K. *Test* only after both lengths are rounded up to a multiple of 128 (`arith/residue_product.py:381, 419`), so the test does not give it. *Caller*, by reading: `orbit/torus.py:106, 111`, both `len(kcols)`; `orbit/suprema.py:215, 228`, both `len(cols)`; `orbit/box.py:110, 341, 1034`, both the product of the first two torus sizes; `defect/projected.py:306, 317, 333`, both `n_samples`; `cells/elimination.py:452-456, 470, 478-479`, all the order of one matrix D. The pages of `orbit/torus.py`, `orbit/suprema.py`, `defect/projected.py` and `cells/elimination.py` state it too. Lengths 129 and 200 would pass the test, and the shorter row would be read as if it ended with zeros.
- Both were made with one plan, and the sum of their numbers of bits fits it. *Test*, `arith/residue_product.py:419-420`.
- No bit 1, 2 or 4 of the fault word was set while the operands and the product were made. *Test, later:* `orbit/torus.py:145`, reached from `orbit/box.py:926, 940` and `defect/projected.py:608`; `orbit/suprema.py:246`; `orbit/box.py:1187`; for `arith/backends.py:242`, `cells/block_leaves.py:377` (`FrequencyForm.block` is called only at line 367 there). All kernels run on the current stream. `orbit/` and `defect/` make no other stream, and in the cells the other one only copies to the host (`cells/block_leaves.py:87-99, 277`). So no report is lost.
- `product_of_integers` and `error_bound` satisfy their contracts (page of `arith/residue_product.py`): each part of h+l has |l| ≤ u|h|, and

  |h_ij + l_ij − Σ_k â_ik b̂_jk| ≤ row1_i·col1_j + row2_i·col2_j + 2⁻¹⁰⁵|h_ij|, with col1_j ≥ ‖b̂_j‖, row2_i ≥ ‖â_i‖, and all four numbers ≥ 0.
- The constants of lines 819, 820: `_UP` = 1+2⁻⁵⁰ exactly; `SQRT2_UP` is the double after RN(√2). *Specification.*

**Concludes.** Outputs: the returned ball, not yet evaluated; and possibly bit 2 of the fault word. The operands are not changed. If no bit was reported, the ball encloses, after its evaluation, for each i, j

Z_ij = Σ_k A_ik B_jk.

There is no conjugation. If both operands were read as real rows (`real`), the sum runs over the 2K real parts, so Z_ij is the real part of Σ_k A_ik·conj(B_jk).
- Each part has |l| ≤ u|h|.
- If the radius is finite, all entries and all radii of row i of A and of row j of B are finite.
- A norm of radii may be infinite or not a number, without a report. Then the radius is not finite.
- Real and complex products are covered. With K = 0 or without rows the launch of an empty grid is refused and the call stops (`arith/residue_product.py:392, 402`).
- If the call fails, nothing old was changed; only bits of the fault word can remain.

**Computes.** Let ρ_i, σ_j be the bounds `rad_norms` for the norms of the radii of the rows, and f = `_UP`, or RN(`SQRT2_UP`·`_UP`) for complex h. RU is rounding upwards.
- r1 = RN(RN(row1+ρ)·f), r2 = RN(RN(row2+ρ)·f), c2 = RN(RN(col2+σ)·`_UP`)
- result: (h, l) with the operation `widen`; it gives the radius RU(r1·col1 + RU(r2·c2 + RU(m·2⁻¹⁰⁵ + 0))), where m = |h|, or |Re h|+|Im h| rounded upwards.

**Why.** |Z − Σ â b̂| ≤ ρ‖b̂‖ + (‖â‖+ρ)σ by the inequality of Cauchy and Schwarz. Since f ≥ 1+4u, RN(RN(x+y)·f) ≥ x+y for all x, y ≥ 0, also for the smallest numbers, where sums are exact. So r1·col1 + r2·c2 ≥ row1·col1 + ρ‖b̂‖ + row2·col2 + (‖â‖+ρ)σ. The term 2⁻¹⁰⁵m pays the last part of the product error. The factor √2 in f is not needed for this.

**Used by.** `orbit/torus.py:113`; `orbit/suprema.py:230`; `orbit/box.py:479, 1074`; `defect/projected.py:336`; `arith/backends.py:242`. Each evaluates the result at once.

**Open.** Nothing.

## `ball_product_sharp` (lines 863-888)

**Assumes.** The assumptions of `ball_product` about the operands, the plan and the report, with these differences. The notation is the same.
- No operand is read as real rows. *Test*, line 866.
- |l| ≤ 2u|h| for each part of the stored entries. Here the sizes of the entries are taken from the high words only. *Caller:* part of "encloses".
- The arrays of the two balls have not been changed since the operands were made; they are read again in lines 870-871. *Caller:* `arith/backends.py:261, 269, 280` make the operands in the same expression.
- No bit 1, 2 or 4 is reported, also not by the second product below. *Test, later:* `cells/block_leaves.py:377, 435`; `cells/block_zero.py:423, 476`; `cells/elimination.py:203, 249`; `cells/suprema.py:249, 268`; `count/geometry_stage.py:61`. One stream, as at `ball_product`.
- Both rows have the same true length K. No line tests it: the test compares the lengths only after rounding up to a multiple of 128 (`arith/residue_product.py:419`), see `ball_product`. Unequal lengths would here also put the two halves of the second product against the wrong partners, so that the radius would be wrong too; a test of equality would be one line. *Caller:* `arith/backends.py:261, 269, 280` pass it on from `mm` and `hm` (lines 297, 309 there), which do not compare the lengths on this way. The page of `arith/backends.py` (`BallBackend.product_nt`, "Equal lengths") goes through every call of `mm` and `hm` in `cells/` and gives for each the reason why the two numbers are equal.

**Concludes.** Outputs: the returned ball, not yet evaluated; and possibly bits 1, 2, 4 of the fault word, also from the second product. If no bit was reported, the ball encloses Z_ij = Σ_k A_ik B_jk after its evaluation.
- Each part has |l| ≤ u|h|.
- If no bit was reported, all entries and all radii of row i of A and of row j of B are finite. A radius that is not finite sets bit 1 here, and so does a row of radii with a norm of 10¹⁰⁵·2⁻¹⁰⁰ or more. Then the reader of the word raises an error, and nothing goes on with an infinite radius. In the cells this error is caught, and the block is marked as failed (`cells/block_leaves.py:304, 339, 378, 394`).
- Real and complex products, and operands without low part or without radius, are covered.
- If the call fails, nothing old was changed.

**Computes.** An enclosure whose radius is found entry by entry. Let α, β be the radii of the entries of A and B, and mod(z) = RN(|h|·`_UP`), or RN(RN(|Re h|+|Im h|)·`_UP`) for a complex entry.
- h, l and row1, col1, row2, col2 as for `ball_product`
- two real matrices with rows of length 2K: [mod(â_i), 2¹⁰⁰α_i] and [2¹⁰⁰β_j, RN(RN(mod(b̂_j)+β_j)·`_UP`)]. Every positive entry below 2⁻³⁰⁰ is raised to 2⁻³⁰⁰; 0 stays 0.
- R⁰ = the product of these two matrices by integers of 40 bits, and F its four error numbers
- inner ball: (h, l) with radius RN(|R⁰|·2⁻¹⁰⁰(1+2⁻⁵⁰))
- first `widen` with 2⁻¹⁰⁰·F, second `widen` with RN(row1·f), col1, RN(row2·f), col2. Each adds its products and 2⁻¹⁰⁵m, rounded upwards.

**Why.** The exact product Y of the two real matrices is at least 2¹⁰⁰ Σ_k (|â_ik|β_jk + α_ik(|b̂_jk|+β_jk)), and the sum is a bound for |Z − Σ â b̂|. The factors `_UP` pay the low words (at most 2u|h|) and the roundings; for very small entries the floor 2⁻³⁰⁰ does. |R⁰|, its low word and the terms F bound Y from above. The low word of R⁰ (at most u|R⁰|) is not kept, and the last part 2⁻¹⁰⁵|R⁰| of the error of this product is not added. The factor 1+2⁻⁵⁰ pays both: RN(|R⁰|·2⁻¹⁰⁰(1+8u)) ≥ |R⁰|·2⁻¹⁰⁰(1+u+2⁻¹⁰⁵). (The two terms 2⁻¹⁰⁵m do not help here: m is the size of h, not of R⁰.) Scaling by 2⁻¹⁰⁰ loses nothing, since R⁰ is 0 or at least about 2⁻⁶⁷⁸, and the two row numbers of F are 0 or at least about 2⁻⁴⁴⁵. The second `widen` pays the error of the product of the middles.

**Used by.** `arith/backends.py:241` (from 261, 269 there) and `arith/backends.py:280`: all long products of the cells.

**Open.** Nothing.

## `_short_constant` (lines 895-897)

**Assumes.**
- n is a whole number with 0 ≤ n ≤ 4095. *Caller:* line 1037 passes K, or 2K if both factors are complex; line 1065 passes 2K. K < 2048 is tested before, in lines 1034 and 1057, so n ≤ 4094.
- Products of doubles in Python round to nearest. *Specification.*

**Concludes.** The only output is a double c with

c ≥ (1+2⁻⁴⁰)·(1+u)ⁿ⁺²·X_n·u², X_n = 9 + 4n + n(n+1)/2.

This is the size that `short_product_columns` in `arith/kernels/balls.cuh` asks for a sum of n products.

**Computes.** c = RN(X_n·2⁻¹⁰⁶·(1+2⁻³⁹)).

**Why.** X_n is a whole number below 2²⁴, so X_n·2⁻¹⁰⁶ is exact and only one rounding remains: c ≥ (1−u)(1+2⁻³⁹)X_n u². With n+2 ≤ 4097, (1+u)ⁿ⁺² ≤ 1/(1−4097u) < 1 + 0.51·2⁻⁴⁰. And (1+2⁻⁴⁰)(1+0.51·2⁻⁴⁰) < 1 + 1.52·2⁻⁴⁰ < (1−u)(1+2⁻³⁹).

**Used by.** Lines 1037 and 1065.

**Open.** Nothing.

## `_dims` (lines 900-905)

It gives the numbers of rows and columns of a matrix X and the two steps in memory from row to row and from column to column. With `adjoint` both pairs are exchanged; so entry (i, j) of the adjoint is read at the place of entry (j, i) of X. The conjugation is made later, in the kernel. The steps are those of the high part. They serve for the low part and the radius too, because all three parts have one layout (*test*, lines 259-265, in `Ball.leaf`; the balls made at line 1096 have it by construction). The matrix has two axes: with any other number the unpacking in the caller raises an error of Python, and there is no result. The argument A is not used. Callers: `_direct_product` (line 1032), `short_product` (line 1080), `accumulate` (line 1161).

## `_check_normalised` (lines 1010-1020)

**Assumes.**
- Each argument is an evaluated ball. *Caller:* lines 1074-1076 and 1102-1104.
- While the fault word is read and written back in line 1020, nothing else writes it. *Specification and reading:* all steps run on the current stream, in order; the only other stream of the callers copies to the host (`cells/block_leaves.py:87-99, 277`; `orbit/box.py:230` has none).
- The word is read before the product is used. *Caller:* the lines named under `short_product` and `short_product_batch`.

**Concludes.** The only output is bit 32 of the fault word; other bits stay, no array is changed, and the call never stops by itself. If the bit is not set by this call, then for each part of each entry with high word h and low word l:
- h finite: l is finite and |l| ≤ 2u|h|; so h = 0 gives l = 0;
- h infinite: l is not "not a number"; h not a number: l = 0. Such an entry gives a radius that is not finite in the products below, or it meets an exact 0.

A missing or empty low part counts as 0 and is accepted. The test says nothing about the radius. It does **not** give |l| ≤ u|h|, which the one-pass product needs (see `_direct_product`).

**Computes.** Bit 32 is set if for some part neither |l|·2⁵² ≤ |h| nor l = 0 holds.

**Why.** Multiplying a double by 2⁵² is exact, or it overflows to infinity; then the comparison fails unless h is infinite. A comparison with "not a number" is false, so such an l is reported.

**Used by.** `short_product` (line 1076), `short_product_batch` (line 1104).

**Open.** Nothing.

## `_direct_product` (lines 1030-1046)

**Assumes.**
- A and B are evaluated balls that enclose the exact matrices, with small low words. *Caller:* `short_product`, lines 1078 and 1084. Its test in line 1076 gives only 2u; the rest is supplied by the callers of `short_product`, see there.
- The inner lengths agree, K < 2048, and the left factor has M < 262144 rows. *Test*, line 1034.
- The number N of columns fits the grid. *Memory:* more than 2³¹ blocks of 128 columns would need 2³⁸ radii of 8 bytes, 2⁴¹ bytes.
- A start with a grid that the card does not allow is refused, and `cudaGetLastError` directly after it returns the error. *Specification:* CUDA; `Assumptions.md`, section 8, N2.

**Concludes.** The only output is a new leaf with its own arrays; the operands are not changed. Entry (i, j) encloses Σ_k A_ik B_kj, or Σ_k conj(A_ki) B_kj with `adjoint`.
- If the radius is finite, |l| ≤ u|h| in each part with finite high word, and all high words and radii of row i of the left factor are finite. For the right factor this is not claimed: an entry that meets an exact 0 with radius 0 on the left is not looked at. This is harmless, because the product is then 0.
- All four combinations of real and complex are covered. K = 0 gives 0 with radius 0. M·N = 0 gives an empty matrix.
- M = 262141, 262142, 262143 pass the test, but need 65536 blocks in one direction; 65535 are allowed. The launch is refused, line 1045 stops, and there is no result.

**Computes.** For each entry a running pair takes the K products, each with high and low words, and is made normal at the end. Upwards rounded: μ = Σ m_a m_b with m = |h| or |Re h|+|Im h|; ϱ = Σ [m_a(1+2⁻⁵²)·r_b + r_a·(m_b(1+2⁻⁵²)+r_b)]. The radius is 0 if μ = ϱ = 0, otherwise RU(μ·c + RU(ϱ + 2⁻¹⁰⁰⁰)), with c = `_short_constant`(K), or of 2K if both factors are complex.

**Why.** By the contract of `short_product_direct` (`arith/kernels/balls.cuh`, lines 414-422), with c supplied by `_short_constant`.

**Used by.** `short_product`, line 1078 (the option "direct", chosen only at `orbit/box.py:230`) and line 1084 (more than 2,000,000 columns).

**Open.** Nothing.

## `_direct_batch` (lines 1049-1068)

**Assumes.** As `_direct_product`, for each of the `nb` pairs of matrices; and
- both factors are complex, the inner lengths agree, K < 2048, M < 262144, and both have the same number `nb` < 65536 of matrices. *Test*, lines 1057-1059;
- nothing about empty matrices: an empty grid is refused, and line 1067 stops.

**Concludes.** The only output is a new leaf of shape `nb`×M×N. Matrix z of it encloses the product of matrix z of A (or of its adjoint) and matrix z of B, with the further claims of `_direct_product`. **No call of the program gets here:** it needs the option "direct" of `short_product_batch`, and none of its calls gives it.

**Computes.** The same kernel steps as `_direct_product`, with c = `_short_constant`(2K). Matrix z begins z times the step of the first axis after the beginning of the array.

**Why.** `short_product_batch` has evaluated A and B. With `adjoint` the two lengths and the two steps of the left factor are exchanged, so entry (i, k) of A_z* is read at the place of entry (k, i) of A_z, and the kernel conjugates it. The kernel is `short_product_direct_batch` (`arith/kernels/balls.cuh`), which assumes items 1 to 5 of `short_product_columns` for each pair:
1. K ≤ 2047: line 1057.
2. The constant: both factors are complex, so n = 2K ≤ 4094, and `_short_constant`(2K) concludes the bound.
3. The balls enclose the entries, with small low words: assumed. A caller would owe this, because line 1104 tests only |l| ≤ 2u|h|; there is no such caller.
4. All places lie in the arrays: the inner lengths and the numbers of matrices agree (lines 1057-1058), and the three parts of a leaf have one layout (`Ball.leaf`).
5. The outputs are three new arrays without gaps (line 1060), so matrix z begins at place z·M·N, as the kernel writes it.

The start must be accepted; otherwise line 1067 stops (*specification* N2). Then the contract of the kernel gives the claim for each entry (z, i, j), each written once. If nb·M·N = 0, there is nothing to show, whether the empty grid is refused or not. ∎

**Used by.** `short_product_batch`, line 1106; never reached.

**Open.** Nothing.

## `short_product` (lines 1071-1096)

**Assumes.**
- A and B enclose the exact matrices. *Caller:*
  - `arith/backends.py:296` (`mm`) and `arith/backends.py:308` (`hm`), which pass on the matrices of the cells;
  - `cells/block_zero.py:228, 238`: a map of the skeleton, and the ball of `ball_of_pair` or a first product;
  - `orbit/box.py:230`: a matrix of rational numbers and results of a kernel.
- |l| ≤ 2u|h| in each part. *Test*, line 1076: a pass means bit 32 is not set. This is enough for the two-pass way.
- On the one-pass way (option "direct", or N > 2,000,000 columns) the low words are small, as defined at `evaluate`. No line tests it. For `orbit/box.py:230` it is supplied: the matrix by the test in line 280 (`defect/defect.py:361-364`), the other factor as result of a kernel. At `cells/block_zero.py:228, 238` this way is not taken: N is at most the order of a complex matrix that lies on the card, and order 2,000,000 would need 6·10¹³ bytes. For `mm` and `hm`: all factors come from the functions of `arith/backends.py` and are small, except the pair of `cells/elimination.py:207`, which never comes here with so many columns (`evaluate`, Why, "Pairs with radius 0"; page of `arith/backends.py`, `BallBackend.mm`, "Low words"). For the products that can be so wide by their shape, the pages of the callers give the reason for both factors: `cells/cell_form.md`, section "What the calls into `arith/` hand on" (261, 394, 719, 723, 831, 834); `cells/cell_geometry.md`, assumption (B) (267, 275); `cells/field_products.md`, `FieldMultiplier.__call__` (55, 56); `cells/suprema.md`, `CellSuprema.values_at_nodes` (223, 224).
- The inner lengths agree and K < 2²⁰. *Test*, line 1082. On the one-pass way line 1034 asks for more: K < 2048 and M < 262144. So a product with more than 2,000,000 columns and K ≥ 2048 stops the call.
- Both factors are matrices, with two axes. *Test* for the left one, by `_dims`. For the right one no line tests it, and a third axis would be ignored. *Caller*, by reading: all right factors are matrices.
- The number M of rows is at most 2³¹ − 16, because the kernel gets it with 32 bits. *Memory:* from 2³² on, result and left factor need at least 32·2³² bytes, about 1.4·10¹¹ (for K = 0 the result alone 1.0·10¹¹). From 2³¹ to 2³² the card is asked for a grid of size 0 or less and refuses, so the call stops. For the 15 values just below 2³¹ the two arrays need 7·10¹⁰ bytes, which a card may have. But then K < 64, since 64 columns would take 1.1·10¹² bytes. So the first kernel is chosen (line 972), M + 15 in line 967 leaves the 32 bits, the number of blocks is out of range, and the start is refused (by reading; page `arith/kernels/short_products.md`). This takes for granted that the sum wraps around to a negative number, as it does on usual processors; the C++ standard does not define it. With three stored words for each entry, as the matrices of the cells have, memory excludes 2³² rows and more if K ≥ 1 (page `arith/kernels/short_products.md`, `tile_product`, assumption 3; `LIMITS.md`, row 41).
- Rounded operations, exchange between threads and the vote of 32 threads on the card. *Specification.*
- The fault word is read before the result is used. *Caller:* `cells/block_leaves.py:377, 435`; `cells/block_zero.py:423, 476`; `cells/elimination.py:203, 249`; `cells/suprema.py:249, 268`; `count/geometry_stage.py:61`; for `orbit/box.py:230`, `orbit/torus.py:145`. One stream, see `_check_normalised`.

**Concludes.** Outputs: a new leaf with its own arrays; bit 32 of the fault word; and A, B are evaluated in place, with the same exact values. If the bit was not set, entry (i, j) encloses

Σ_k A_ik B_kj, or Σ_k conj(A_ki) B_kj with `adjoint`.

- If the radius is finite, |l| ≤ u|h| in each part with finite high word.
- On the two-pass way a finite radius means that all words of the entry are finite and |h| < 2¹⁰¹⁹ (`tile_product`, conclusion 3, page `arith/kernels/short_products.md`). `congruence_pair` (`cells/block_zero.py:243`) needs it. On the one-pass way this is not claimed.
- If the radius of entry (i, j) is finite, all high words and radii of row i of the left factor are finite. `closing_factor` in `cells/band_closing.py` needs this. On the two-pass way the same holds for column j of the right factor; on the one-pass way it does not.
- All combinations of real and complex, both values of `adjoint`, and both options are covered. The option "direct" is chosen only at `orbit/box.py:230`; every backend of the program has "two_pass" (`arith/backends.py:172`, and no call that makes one changes it).
- K = 0 gives 0 with radius 0. M·N = 0 gives an empty matrix.
- If a test stops the call, only the evaluation of A, B and perhaps bit 32 remain. Where the cells catch this (`cells/block_leaves.py:304, 339, 378, 394`), the word is cleared, and if a bit was set, all stored products are thrown away (lines 282-292 there). The fifth catch, line 249 there, clears nothing, but no product is formed inside it.

**Computes.** Two passes over k for each entry, m = |h| or |Re h|+|Im h| rounded upwards.
- First pass, upwards: μ = Σ m_a m_b, ϱ = Σ [m_a(1+2⁻⁵²)·r_b + r_a·(m_b(1+2⁻⁵²)+r_b)].
- s = the power of two with 2μ < s ≤ 4μ, but at least 2⁻⁸⁵⁰. Radius: 0 if μ = ϱ = 0; +∞ if μ is 2¹⁰¹⁶ or more, or not a number; RU(ϱ + 2⁻¹⁰⁰⁰) if only μ = 0; otherwise RU(RU(s·c + ϱ) + 2⁻¹⁰⁰⁰), c = RU((n·w+1)·2⁻¹⁰⁶), n = number of terms, w = 36 for real factors, 72 if one is complex, 144 if both are.
- Second pass: S = 1.5s, G = 0. For each real product of parts: S' = RN(ab+S), d = S'−S, G gets the rest ab−d and the two mixed terms with low words, each step with one rounding. After 4 or 8 terms the pair (S, G) is made normal. At the end h+l = (S−1.5s)+G, made normal.

If there are fewer than 200 blocks of 16 rows and 64 columns, and K ≥ 64, the sum over k is cut into four parts, each with its own μ, ϱ, s, and joined with `ball_add`. For N > 2,000,000 `_direct_product` does the work.

**Why.** In the order of the lines.

*Lines 1073-1076.* The option is one of the two words, or the call stops. `evaluate` makes A and B leaves that enclose the same exact matrices. If bit 32 is not set, `_check_normalised` gives |l| ≤ 2u|h| for each part with finite h. (If A and B enclose the exact matrices, a finite radius and finite high words give this too, by (B1) on the page `arith/kernels/balls.md`.)

*One-pass way, lines 1078 and 1084.* This is `_direct_product`; its assumptions on the low words are the third item above, its other ones are tested there. It concludes all that is claimed for this way. The test in line 1076 accepts low words up to 2u|h|, but the constant of the one-pass way is derived for small ones. With only 2u|h| the same derivation would give about 17 + 6n + n(n+1)/2 instead of 9 + 4n + n(n+1)/2. No call needs this, see Assumes.

*Lines 1080-1082.* `_dims` gives M, K and the two steps in memory; with `adjoint` they are exchanged, so entry (i, k) of A* is read at the place of entry (k, i) of A. Then K is the inner length of both factors and K < 2²⁰.

*New arrays, lines 1086-1088.* `mid` is one new array without gaps of 2·M·N numbers. Its halves do not overlap, and entry (i, j) of each half and of the radius has the place i·N + j. So the three parts have one layout, and the leaf of line 1096 needs no test. If M·N = 0, the result is empty and nothing is to show.

*The kernel, lines 1090-1095.* The start function gets one product, with steps 0 between products. N ≤ 2,000,000 gives at most 62500 blocks in the direction of the columns, so it does not return −1. It takes one of the two kernels `short_product_two_pass`, `short_product_staged` with the grid that their sections ask for. Their other assumptions are items 1 to 7 and 9 of `tile_product`: item 1 is line 1082; item 2 is line 1089; item 3 is the assumption on M; item 4 is the step for lines 1073-1076 with the first assumption (an infinite radius or high word claims nothing there); item 5 is line 1082 and `Ball.leaf`; item 6 are the new arrays; item 7 is the one stream; item 9 is the specification. A refused start gives a number other than 0, and line 1095 stops (*specification* N2).
So each entry is written once and encloses the entry (i, j) of A·B or A*·B, that is, the sum above. Conclusions 3 and 4 of `tile_product` are the claims on finite words, on 2¹⁰¹⁹ and on the row and the column. Conclusion 5 there gives 0 with radius 0 for K = 0.

*A failed test.* Before the last line only `evaluate`, `_check_normalised` and the kernel act, and the kernel writes only the new arrays. So A, B in evaluated form and bit 32 are all that remains. ∎

**Used by.** `arith/backends.py:296, 308`; `cells/block_zero.py:228, 238`; `orbit/box.py:230`.

**Open.** Nothing.

## `short_product_batch` (lines 1099-1124)

**Assumes.** As `short_product`, for each of the `nb` pairs of matrices, with
- both factors complex, equal inner lengths, K < 2²⁰, both with the same number `nb` < 65536 of matrices. *Test*, lines 1114-1115. Both have three axes: *caller*, by reading;
- |l| ≤ 2u|h|. *Test*, line 1104, by bit 32. Nothing more is needed, because only the two-pass way is used;
- both factors enclose the exact matrices. *Caller:* `cells/block_leaves.py:431` (maps of the skeleton and a matrix made Hermitian), `cells/cell_form.py:908`, `cells/elimination.py:278, 517, 518, 523, 524`;
- the word is read before the result is used. *Caller:* `cells/block_leaves.py:377, 435`; `cells/block_zero.py:423, 476`. One stream.

**Concludes.** Outputs: a new leaf of shape `nb`×M×N with its own arrays; bit 32; A and B are evaluated in place. If the bit was not set, matrix z encloses A_z·B_z, or A_z*·B_z with `adjoint`. If a radius is finite, all words of the entry are finite, |h| < 2¹⁰¹⁹ and |l| ≤ u|h| in each part (`tile_product`, conclusion 3), and all high words and radii of the row and the column used are finite.
- Every entry is computed. There is no option for the lower triangle only: `cells/elimination.py:518, 524` form Z*·Z in full.
- If N > 2,097,120 = 32·65535, the launch function returns −1 (line 969) and line 1123 stops. With `nb`·M·N = 0 the result is empty.
- The option "direct" is never given.
- If a test stops the call, the same holds as for `short_product`.

**Computes.** As the two-pass way of `short_product`, for each z. The number of blocks that decides between the two kernels is counted over the whole batch.

**Why.** As for the two-pass way of `short_product`; only this differs.
- *Lines 1108-1112.* Lengths and steps are taken from the last two axes of A, and exchanged with `adjoint`; N is the last length of B.
- *Lines 1114-1115* test that both factors are complex, K < 2²⁰, the inner lengths and the numbers of matrices. So matrix z of A and of B exists for each z < `nb`, and `nb` ≤ 65535 fits the grid.
- *Line 1116* makes three new arrays without gaps. Entry (z, i, j) has the place (z·M+i)·N + j, which is where the kernel writes it. These places differ for different (z, i, j), because i < M and j < N.
- *Lines 1117-1123.* With `nb`·M·N = 0 the result is empty. Otherwise the kernel gets `nb` products and the steps between them, which are the steps of the first axis of A and of B. If N ≤ 2,097,120, the grid is allowed; otherwise the call stops. The contracts of `short_product_two_pass` and `short_product_staged` hold for each z, whichever of the two is chosen. They give the claims for A_z and B_z, with conclusions 3 and 4 of `tile_product` for the finite words, the row and the column. ∎

**Used by.** `cells/block_leaves.py:431`; `cells/cell_form.py:908`; `cells/elimination.py:278, 517, 518, 523, 524`.

**In Lean.** `arith.MatrixCalls.batch_plain.contract` and `batch_adj.contract` (`Audit/Common/MatrixCallsBatch.lean`): the call without and with `adjoint`, two-pass way, factors that enclose in the weak sense; existence for K < 2²⁰, `nb` < 65536 and N ≤ 2,097,120. The model lays the factors out without gaps. The program passes the strides of its tensors, which skip entries for slices (`cells/elimination.py:523`) and are 0 along the batch for the repeated map (`cells/block_leaves.py:429-431`); that the kernel reads the same numbers there is by reading. The model does not cut the number of rows to 32 bits (assumption M ≤ 2³¹ − 16 above; `LIMITS.md`, row 41).

**Open.** Nothing.

## `guard_indices` (lines 1131-1146)

**Assumes.**
- `index` is nothing, a slice, or an array of whole numbers on the card. *Caller:* all calls below. For the first two the function returns at once; a slice cannot leave the array.
- If the array carries a summary (least index, largest index, "all different"), the summary belongs to its present content. *Caller:* `arith/backends.py:47, 65` form it from the content when the array is made. A slice or a joined array is a new object without summary. The arrays are kept and shared (`arith/backends.py:25-49`), so no one may change one in place; a search of `cells/` and of `arith/backends.py` found no such line.
- While the fault word is read and written back in line 1146, nothing else writes it. *Specification and reading:* one stream, see `_check_normalised`.
- The word is read before the result is used. *Caller:* `cells/block_leaves.py:377, 435`; `cells/block_zero.py:423, 476`; `cells/elimination.py:203, 249`; `count/geometry_stage.py:61`.

**Concludes.** No return value. There are two ways:
- *With summary:* the call stops, before the caller starts any work, unless all indices lie in 0, …, n−1 and, with `once`, are all different.
- *Without summary:* bit 16 of the fault word is set if an index lies outside 0, …, n−1, or, with `once`, occurs twice. The call does **not** stop.

If the call does not stop and bit 16 is not set, all indices lie in 0, …, n−1 and, with `once`, are different. An empty array is accepted. No array is changed.

**Computes.** With whole numbers, without rounding: comparison with 0 and n; with `once`, the number of times each index occurs.

**Why.** The indices are first cut to 0, …, n−1, so for n ≥ 1 the count itself cannot leave its array; an index outside was already reported by the comparison. For n = 0 a list that is not empty has no right index, and the count has no place to write to. A right list cannot come to this.

*The report can come too late.* The lists are a duty of the callers, supplied by reading only. Without summary the report comes too late to prevent the damage. `accumulate` and the sum in `cells/block_zero.py` then still start their kernel, and it writes to the wrong place, perhaps outside the matrix. If the failure is caught, the program goes on with other arrays on the card that may have been changed, for example the kept index arrays, which nothing renews. So a test after the fact is not enough. The callers that pass sliced, joined, sorted or shifted arrays must have right lists by construction:
  - `cells/band_closing.py:503`; `cells/cell_form.py:233, 687, 689`; `cells/elimination.py:193, 234, 369, 372, 373, 374`: the page of `arith/backends.py` (`BallBackend.accumulate`) gives the reason for each, and so do the pages of these files. At `cells/cell_form.py:233` the full list is tested before the first start. At `:687, 689` the list is a piece of the port columns, cut at `:686`; these are different places inside the matrix by `port_matrices` (`cells/columns.py:301-349`, conclusions 2 and 3).
  - `cells/band_closing.py:268, 270`: not reached, because no port acts on the band (*data check* `checks/mode_rule.py:65`).
  - all calls of `add_into` with an added axis: page of `arith/backends.py`, `BallBackend.add_into`.
  - `cells/block_zero.py:139-142`: the caller `add_real_form` chooses only target places and source rows that exist (page of `cells/block_zero.py`).

**Used by.** `accumulate` (lines 1168, 1169); `arith/backends.py:340, 341`; `cells/block_zero.py:139, 140` (with `once`), 141, 142 there (without).

**Open.** Nothing.

## `accumulate` (lines 1156-1181)

**Assumes.** M is a ball matrix, X a ball matrix with m rows and n columns (after exchange, if `adjoint`), f = `factor`.
- X encloses S. *Caller:* in all calls listed below X is a result of a kernel, a part of one, or a matrix of the geometry or of the closing, and these enclose in the full sense, with small low words (`accumulate_kernel`, item 1, page `arith/kernels/balls.md`).
- M encloses T, at least in the *weaker sense* (top of the same page: |l| ≤ 2u|h| in place of "small"). This is asked place by place: what is claimed for one place needs it only there. *Caller:* M is a matrix of zeros to which earlier sums were added, so it encloses in the full sense; or, at `cells/elimination.py:234`, a pair with radius 0, for which the weaker sense is known on and below the diagonal (`form_below_ball`, page `arith/front.md`). Above the diagonal nothing is known there, and nothing is claimed. No line tests the low words.
- M is complex, has the three arrays, and its rows lie without gaps. *Test*, line 1163, for the type and the gaps; three arrays: *caller*, all targets are made by `zeros` or as a leaf of three arrays.
- Each index list is missing, which means all rows or columns, or it has 64-bit whole numbers without gaps and the right length. *Test*, lines 1149-1153 and 1164.
- All indices lie inside M and are different within each list. *Test*, lines 1168-1169 by `guard_indices`: a stop, or only bit 16. *Caller* for the lists without summary: see there, under Why.
- M and X share no memory. No line tests it. Example of what would happen: M = [[0,1],[2,0]], X the transposed view of M, f = 1. If the entries are done one after the other, the first becomes 1+2 = 3 and the second 2+3 = 5 instead of 3. *Caller:* in all calls that were read, M is one of the matrices F, Fy, or a new matrix, and X is a new product, a matrix of the geometry, or a part of another matrix:
  - `cells/cell_form.py:152, 161, 831, 833, 849`: M is new;
  - `cells/cell_form.py:166, 167` (called at 213, 689, 1200, 1217 there and at `cells/band_closing.py:270`), 187-190, 204-206, 214, 233, 235, 253, 487, 489, 557, 558, 561, 578, 590, 851, 994, 998, 1130, 1133: M is F or Fy;
  - `cells/elimination.py:193, 234, 369, 372, 373, 374`; at 373 X is a part of Y and M a separate array;
  - `cells/band_closing.py:268, 477, 503, 519`.
- f is a number that `Exact.of` reads. *Caller.* An infinite factor raises an error.
- The number of entries is below 2³⁸. *Memory:* the entries are different places of M, and 2³⁸ entries of 40 bytes are 10¹³ bytes.
- The word is read before M is used. *Caller:* `cells/block_leaves.py:377, 435`; `cells/block_zero.py:423, 476`; `cells/elimination.py:203, 249`. One stream.

**Concludes.** No return value. Outputs: the three arrays of M are overwritten in place; bit 16 of the fault word; X and M are evaluated in place. If bit 16 was not set, then afterwards

- if entry (rows_i, cols_j) of M enclosed T(rows_i, cols_j), at least in the weaker sense, then it now encloses T(rows_i, cols_j) + f·S_ij, or + f·conj(S_ji) with `adjoint`; f itself is not conjugated. It does so in the full sense if the entry of X is not stored as exactly 0, or if the old entry enclosed in the full sense. Otherwise the place is not touched and the weaker sense stays;
- every other entry is unchanged;
- if the new radius of an entry (rows_i, cols_j) is finite, then its old radius was finite, and so were the radius and the high words of the entry of X that belongs to it.

Every array that shares memory with M sees the new numbers; `cells/band_closing.py:477` relies on this. For f = 0 or an empty X nothing is changed, which is right. All kinds of f are covered. Entries of X with high words 0 and radius 0 are left out, which is right because then S_ij = 0. If a test stops the call, or if the launch fails, M is unchanged.

**Computes.** f is written as a ball: high and low words of its two parts by `rational_to_ball`, radius 0 or the next double above the sum of the two radii. Then for each entry x of X, conjugated if `adjoint`:
- f with an imaginary part: x := x·f, product of complex balls (no call has such an f)
- f = 1: x stays
- f = ±2ᵏ, held exactly: x := the scaled ball, with 2⁻¹⁰⁰⁰ added to the radius
- any other real f: x := x·f, complex times real
- the entry of M becomes the ball sum of the old entry and x.

**Why.** The kind of f is chosen from the exact fraction and from its stored ball: "power of two" is taken only if low word and radius are 0 and the high word has the mantissa ±½. The five numbers of f enclose f, by `rational_to_ball` and the rounding upwards of the radius. The rest is the contract of `accumulate_kernel` (page `arith/kernels/balls.md`), which is proved in Lean. It asks for X and f in the full sense and for M in the weaker sense, place by place, and it gives the first two conclusions above.

*Finite radii.* Let the new radius at a changed place be finite. The last step is `ball_add_CC`; by its conclusion 1 the old radius, and the radius and the high words of the second summand, are finite. For f = 1 this summand is the entry of X. Otherwise `ball_mul` (conclusion 1) or `ball_scale2` (conclusion 3) gives finite radius and high words of the entry of X. An entry of X that is left out has high words 0 and radius 0, and the place keeps its old radius. ∎

**An addition that no call needs.** For real f, |l| ≤ 2u|h| would be enough for X too. This is shown here by hand only; the contract of the kernel does not say it, and nothing above rests on it.

*Real f that is no power of two, and X with |l| ≤ 2u|h| only.* The contract of `ball_mul` is written for small low words on both sides. Here f has |l_f| ≤ u|h_f|, by the test in `rational_to_ball`, and this is enough. Take one part of x, and scale by powers of two so that 1 ≤ P = |h_x h_f| < 2. The error of the rounded product of the high words is at most u and is kept exactly.
- P < 3/2: the first mixed sum is at most 4u and loses at most 2u²; the second is below 8u and loses at most 4u²; the product of the low words, at most 2u²P, is left out. Together 6u² + 2u²P ≤ 8u²P.
- P ≥ 3/2: both sums are below 8u and lose at most 4u² each. Together 8u² + 2u²P ≤ 8u²P, since P ≥ 4/3.

So the error is at most 8u²P = 2⁻¹⁰³P, the constant in the radius. For complex x the two parts add up. Losses by very small numbers are paid by 2⁻¹⁰⁰⁰. The known example with an error of 1.218 radii (page of `arith/backends.py`, `BallBackend.scale`) has large low words in **both** factors, so it does not apply. A trial with 400,000 random pairs and exact fractions gave at most 0.972 of 2⁻¹⁰³P.

*f = ±2ᵏ, and X with |l| ≤ 2u|h| only.* The contract of `ball_scale2` asks for small low words, so this case has its own proof. Let η = 2⁻¹⁰⁷⁴, and let the new radius be finite; then all high words are finite. Take one part of x, with h' = RN(hf) and the new low word l'.
- *Scaling.* h' loses at most η/2, and l' less than 2⁻¹⁰²⁰ (`scaled_low_part`, conclusion 1, which needs only |l| ≤ 2u|h|). For both parts together this is below 2⁻¹⁰¹⁹. The summand 2⁻¹⁰⁰⁰ of the radius pays for it. So the distance of f·x from the new middle is at most the new radius.
- *Low word.* l' = 0, or l' = RN(lf) and |l'| ≤ 2u|hf| + η/2 ≤ 2u(|h'| + η/2) + η/2 = 2u|h'| + (1/2 + u)η. So |l'| exceeds 2u|h'| by less than η. If h' = 0, then |lf| ≤ uη, so l' = 0.
- *Sum.* Conclusion 2 of `pair_sum` stays true if the low word b' of one summand (b, b') exceeds 2u|b| by less than η. Let (a, a') be the other summand, T = |a| + |b| > 0 and 2ᵏ ≤ T < 2ᵏ⁺¹. The proof there uses the low words only through |a'+b'| ≤ 2uT. For k ≤ −1022 it needs |a'+b'| < 2⁻¹⁰²¹, which is still true; both sums are then exact. For k ≥ −1021 it needs |a'+b'| ≤ c·u·2ᵏ, with c = 3 if T < (3/2)2ᵏ and c = 4 otherwise. Now 2uT < c·u·2ᵏ, so |a'+b'| < c·u·2ᵏ + η. Both a'+b' and c·u·2ᵏ are multiples of η, so |a'+b'| ≤ c·u·2ᵏ after all. If T = 0, all four words are 0.

So the sum has the error 4u²T as always, which its radius pays, and the new low word has |l| ≤ u|h| (`pair_sum`, conclusion 1). (270,000 random sums near 0, computed with exact fractions, agree; in 14,000 of them |l'| > 2u|h'|. This is a check, not a part of the proof.)

**Used by.** `arith/backends.py:318`, and through it all lines listed above. `checks/selftest_stage.py:901` is a test of the program itself.

**Open.** Nothing.

## `ball_of_pair` (lines 1184-1194)

**Assumes.**
- h is finite in every part. *Caller:* the only call is `cells/block_zero.py:223`, in `congruence_pair`. That function is called at `cells/block_zero.py:419` and `cells/block_leaves.py:376`, both directly after `eliminate_front`. The last scaling there reports every high word of the lower triangle that is not below 10³⁰⁰, also "not a number" (`arith/front.py:416`, `arith/kernels/front_kernels.cuh:621-623`), and `arith/front.py:417` stops on a report. The upper triangle is a copy (`cells/block_zero.py:206`).
- l is finite, and |l| ≤ 2u|h| in each part; where |h| ≥ 2⁻⁹⁶⁹, even |l| ≤ u|h|. Without the last the output does not enclose: the radius 2⁻¹⁰⁰⁰ does not pay for a low word that is not small. *Caller:* the pair comes from `eliminate_front`, and its page concludes all of this for the lower triangle, the first two also for very small numbers. No line tests it here. For |h| ≥ 2⁻⁹⁶⁹ the later products test it (line 1076). For smaller h they cannot: l is already replaced by 0, also if it was infinite or not a number.
- h lies in memory without gaps. *Test*, line 1191. l has the same layout: *test*, line 1194 through `Ball.leaf`.

**Concludes.** The only output is a leaf (h, l', r). The array h is shared with the argument, not copied; l' and r are new. Each entry encloses the exact number h+l given by the pair, with radius 2⁻¹⁰⁰⁰ in every entry, also for zeros. |l'| ≤ 2u|h|, and l' is 0 or belongs to a part with |h| ≥ 2⁻⁹⁶⁹. This is what the two-pass products at `cells/block_zero.py:228, 238` need. Real and complex pairs are covered. The function changes neither argument.

Since l' ≠ 0 only where |h| ≥ 2⁻⁹⁶⁹, and `eliminate_front` concludes |l| ≤ u|h| there, even |l'| ≤ u|h| holds for its one caller.

**Computes.** l' = 0 for each real or imaginary part with |h| < 2⁻⁹⁶⁹, and l' = l otherwise. The middle changes by at most the parts of l that were set to 0.

**Why.** Such a part has |l| ≤ 2u|h| < 2⁻¹⁰²¹. At most two parts are dropped in one entry, so the distance is at most √2·2⁻¹⁰²¹ < 2⁻¹⁰⁰⁰. If h were infinite or not a number, the entry would get a finite radius and the claim would be empty; therefore the first assumption.

**Used by.** `cells/block_zero.py:223`.

**Open.** Nothing.

## Other functions

There are no proposals in this file. "In text" means: a function in C++ or for the card, inside a text of this file.

| function | lines | what it is |
|---|---|---|
| `configure` | 45-48 | glue: sets the switch that keeps very small low words when scaling |
| `_prelude` | 51-53 | glue: first lines of each program text for the card |
| `register_device_ops` | 56-63 | never called: would add operations |
| `compile_kernel` | 66-72 | glue: compiles a text once and keeps the result |
| `_stream` | 75-76 | glue: the current stream of the card |
| `_ptr` | 79-80 | glue: address of an array, or none |
| `_broadcast` | 83-93 | glue: common shape of several shapes |
| `Exact.__abs__` | 187-189 | never called (by text search) |
| `_is_power_of_two` | 223-227 | part of `Ball.__mul__` |
| `_column_or_row` | 230-239 | part of `Ball.__getitem__` |
| `Ball.__init__` | 249-253 | glue: stores operation, arguments, type, shape |
| `Ball.from_data.stored` | 270-271 | part of `Ball.from_data` |
| `Ball.from_data.real_view` | 275-276 | part of `Ball.from_data` |
| `Ball.parts` | 286-287 | glue: evaluates and gives the three arrays |
| `Ball.hi` | 290-291 | glue: evaluates and gives the high words |
| `Ball.lo` | 294-295 | glue: evaluates and gives the low words |
| `Ball.rad` | 298-299 | glue: evaluates and gives the radii |
| `Ball.evaluate` | 301-304 | part of `evaluate`: calls it unless the ball is a leaf |
| `Ball._reshaped` | 316-342 | part of `Ball.__getitem__` |
| `resolve_placeholders` | 436-452 | glue: acts only on placeholders, and no line makes one |
| `evaluate.fits` | 471-474 | part of `evaluate`, on a branch that no call takes |
| `SumEnclosure.__init__` | 498-499 | glue: keeps the partial sums |
| `SumEnclosure.enclosure` | 501-507 | never called: `orbit/torus.py:140-165` reads the partial sums itself |
| `FusedKernel.__init__.expression` | 526-564 | part of `FusedKernel.__init__` |
| `FusedKernel.__init__.name_tree` | 566-585 | part of `FusedKernel.__init__` |
| `FusedKernel.source` | 627-628 | glue: gives the program text |
| `FusedKernel.targets` | 631-632 | glue: gives the list of results |
| `launch`, `args_bytes` in text | 713-719 | parts of `_kernel_text`: start of the kernel, size of its arguments |
| `BandTable.sub` | 744-747 | never called |
| `_band_text` | 750-764 | part of `band_apply` |
| `_modulus` | 845-849 | part of `ball_product_sharp`: mod(z) |
| `_floor_positive` | 852-853 | part of `ball_product_sharp`: raises positive numbers to 2⁻³⁰⁰ |
| `_radius` | 856-860 | part of `ball_product_sharp`: the radii, or zeros if there are none |
| `direct_product`, `product` in text | 914-929 | parts of `_direct_product`: grid and start |
| `product_batch` in text | 931-936 | part of `_direct_batch`: grid and start |
| `accumulate` in text | 938-954 | part of `accumulate`: grid and start |
| `two_pass_product`, `product` in text | 959-997 | parts of `short_product` and `short_product_batch`: choice of the kernel, grid, start |
| `_two_passcompile_kernel` | 1001-1007 | glue: compiles that text and declares the types |
| `_empty_outputs` | 1023-1027 | glue: three new arrays, not filled |
| `_index_ok` | 1149-1153 | part of `accumulate`: type, gaps and length of an index list |
