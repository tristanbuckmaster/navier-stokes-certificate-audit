# arith/backends.py

This file gives the matrix operations with which `cells/` and `count/geometry_stage.py` build the matrix of a cell: product, adjoint, multiple, sum, join. They come in two versions with the same names: `BallBackend` works with balls, `FloatBackend` with plain doubles. What `FloatBackend` returns is used only as a proposal or for its size.

- **Words.** u, η, RN, RU, *ball* (h, l, r), *encloses* and *small* are those of `Audit/Common/Words.md`, sections 1 and 2. A *ball matrix* has a ball in each place, and it encloses a matrix if this holds in each place.
- **Every "encloses" on this page is the full definition there,** with small low words and with item 4: beside a finite radius h = +∞ claims only x ≥ −r, and h = −∞ only x ≤ r. Functions that only copy balls, change signs or exchange parts keep all of it, because a change of sign exchanges these two claims.
- **Expression.** A ball matrix may be a formula whose arrays are not computed yet. `BallBackend.evaluate` computes them. Until then the arrays from which it is made must stay unchanged.
- **No report.** Some kernels set a bit in one word on the card when a number is out of range. "No report" means that no bit was set during the call. Who supplies this is said once, in `BallBackend.product`.
- **State.** Every conclusion has its proof here. The proofs use the contracts of `arith/balls.py` and of the kernels. So they are only as good as those pages. The long matrix products rest on `to_integers`, `crt_tile`, `crt_finish` and `error_bound`; their proofs stand on the pages `arith/residue_product.md` and `arith/kernels/residue_product.md`. Where a section has a part **In Lean**, it says what Lean proves of it, and the part **Open** after it what Lean does not prove. `table`, `data`, `adjoint` and `mid` also have theorems in `Audit/arith/backends.lean` that this page does not describe. `index_tensor`, `index_concat`, `view`, `slice`, `zeros` and `cat` have none there. The copy to the card (`index_tensor`, `table`, `data`) rests on the source of PyTorch 2.9.1 ([L12](../Common/Sources.md#l12)).
- **Not covered:** the switch values "plain" and "direct" of `BallBackend`. No call passes them (`cells/suprema.py:38`, `cells/block_zero.py:218, 395`, `cells/block_leaves.py:276`, `cells/elimination.py:464-465`, `count/geometry_stage.py:52` are all the places where one is made). The number `smw` only chooses between two products that are both covered.

## `index_tensor` (lines 29-49)

Gives an array of whole numbers a as an array on the card, with at least one axis. If an array with the same type, shape, bytes and card was asked for before, the earlier one is returned; the bytes themselves are compared, not a hash. The result carries a copy of a in host memory and, for 64-bit integers and at least one entry, three facts: smallest entry, largest entry, and whether all entries are different. The callers use the entries. `guard_indices` (`arith/balls.py:1131-1146`) uses the three facts and then does not look at the card. *Assumption:* nobody writes into a returned array, because the stored one is handed out again. *Caller:* I searched `cells/` for writes into index arrays and found none. A slice or a reshaped copy of the array does not carry the three facts; then `guard_indices` tests on the card. The store is emptied when it has more than 20000 entries; arrays in use stay valid. An empty array gets no facts, and `guard_indices` then has nothing to test. *The copy to the card* has the right numbers: `to_device` (18-22) copies without waiting, from fixed ("pinned") host memory that nobody holds afterwards. *Specification: `Assumptions.md`, section 8, L12 (a): by its source, PyTorch 2.9.1 gives such memory away again only after the copy ([places](../Common/Sources.md#l12)).* `table` and `data` rely on it too.

**Used by.** `cells/cell_form.py:1351` (`dev_index`, the way for almost all index lists of `cells/`), `:707, 708, 848`; `cells/elimination.py:131, 155`; `arith/backends.py:61`.

**Open.** Nothing.

## `index_concat` (lines 52-66)

Joins index arrays p₁, p₂, … to one, and sorts it if asked. If each part carries its host copy, the join is made on the host. With at most 4096 entries it goes through `index_tensor`. With more, a new array is made with the same three facts: smallest entry, largest entry, and "all different", which is recorded only if the smallest entry is ≥ 0 and no number occurs twice. If some part has no host copy, the join is made on the card without the three facts, and `guard_indices` tests there. *Assumption:* the host copy of a part equals the part. *Caller:* the copies are made only by `index_tensor` and by this function, and nobody writes into the arrays (see `index_tensor`). The callers use the entries in the order of the parts, or sorted, and rely on the three facts through `guard_indices`.

**Used by.** `cells/elimination.py:133` (sorted); `cells/cell_form.py:226, 988`.

## `BallBackend.table` (lines 186-213)

**Assumes.**
- Each entry of the matrix X is an Arb ball that contains the wanted real number x. *Caller: all calls below; the pages of `cells/cell_geometry.py`, `cells/cell_form.py` and `cells/suprema.py` must conclude it.*
- For an Arb ball v: `mid` is one exact number; the ball computed for v − h − l contains x − h − l; `upper` of the modulus is not below the modulus of any number in the ball; "v = 0 and v is exact" means x = 0. *Specification: Arb, standing assumption.*
- The double made from an Arb number y is the one nearest to its middle. *Specification: `Audit/Common/Assumptions.md`, section 8, L3; source of python-flint 0.9.0.* Less is enough here: an error of at most 2u|y|, or of at most η near 0, in any direction. The size of l is not taken from this; the test at line 209 gives it.
- The working precision only decides how small the radius is. It is changed inside this call and set back (`arith/precision.py`).
- Line 212 copies to the card without waiting, and the copy has the same numbers. *Specification: `Assumptions.md`, section 8, L12 (a), by the source of PyTorch 2.9.1 ([places](../Common/Sources.md#l12)).*

**Concludes.** The one output is a real ball matrix on the card, of the shape of X. If the call returns:
1. It encloses the matrix of the numbers x.
2. All h, l, r are finite.
3. If x = 0 is stored exactly, then h = l = r = 0. Otherwise r ≥ |x − (h+l)| + 2η.

If an entry is not finite, or too large for a double, or if l is too large, the test at line 208 fails and there is no result. Nothing else is changed.

**Computes.** Exact object: the matrix of the x. For each entry v:
- h = the double of mid(v), l = the double of mid(v − h), e = the double of upper(|v − h − l|);
- r = RN(RN(e·(1+2⁻⁵⁰)) + 10⁻³²⁰).

Then the test (208-211): all h, l, r finite, |l| ≤ RN(u·|h|), r ≥ 0. A comparison with "not a number" is false, so it fails too.

**Why.** *Radius.* Let U be the exact upper bound, so |x−h−l| ≤ U. Then e ≥ (1−2u)U or e ≥ U − η. For U ≥ 2⁻¹⁰²¹ the factor 1+8u covers the losses of e and of the two roundings, and at least 2η is left over. For smaller U each of these losses is at most 2η, and 10⁻³²⁰ is about 2024 η.
*Low word.* If u|h| ≥ 2⁻¹⁰²², then RN(u|h|) = u|h|. Otherwise put h = ±Mη, l = ±mη. The test says that m is at most the whole number nearest to M/2⁵³, with ties to even. So M ≥ 2⁵²+1 if m = 1, and M ≥ (2m−1)·2⁵² if m ≥ 2. This is the second case of "small" with w = η, and conclusion 3 pays: r ≥ |x − (h+l)| + 2η. *It happens:* h = (2⁵²+1)η, l = η passes the test, and l is almost 2u·h.

**Used by.** `cells/cell_form.py:1058`; `cells/cell_geometry.py:34, 35`; `cells/suprema.py:69, 78, 206`. The calls in `cells/cell_geometry.py` stand in `table_of`, which serves that whole file; `:35` is its branch for plain doubles. The table made at `cells/suprema.py:78` is later used through h alone: there |x−h| ≤ r + |l|, and r ≤ 2⁻⁹⁹ is tested at `:79`.

**Open.** Nothing.

## `BallBackend.data` (lines 215-218)

**Assumes.**
- a is an array of doubles, real or complex. *Test: `arith/balls.py:257`; any other type stops the call.*
- a carries no mark "to be conjugated later" or "sign to be changed later", because the kernels read the bare memory. *The first mark: test, `arith/balls.py:257`. The second is not tested here. Caller, by reading: PyTorch sets it on the imaginary part of an array with the first mark, and no call below hands over an imaginary part.*
- If a is not yet on the card, the copy has the same numbers. Line 217 calls `to_device` (18-22), which copies to the card without waiting, from fixed ("pinned") host memory that nobody holds afterwards. An array that is already on the card is returned as it is, without a copy (line 20). *Specification: `Assumptions.md`, section 8, L12 (a) and N4; source and documents of PyTorch 2.9, for L12 (a) the source of 2.9.1 ([places](../Common/Sources.md#l12)).*
- As long as the ball matrix is in use, nobody writes into a. If a is already on the card and stored without gaps, the result uses the same memory (`Assumptions.md`, section 8, N4). *Caller: all calls below. By reading, a is a new array in most of them; the stored closing matrices (`cells/band_closing.py:334, 342`) and the stored matrix at `cells/cell_form.py:389` are only read.*

**Concludes.** The one output is the ball matrix (a, 0, 0), of the shape and type of a.
1. Where the entry is finite, the ball encloses exactly this double. So the ball matrix stands for one exact matrix.
2. Where an entry is not finite, h is not finite, but the radius is 0. By the definition the ball then says for "not a number" nothing, for +∞ only x ≥ 0 and for −∞ only x ≤ 0, for each part. So it encloses the number in which each part that is not finite is replaced by 0, and the ball matrix always encloses one exact matrix (used by `closing_factor`). It need not enclose a number that a caller has in mind. **A reader who looks only at the radius is deceived.** It is enough to look at h too, or to look at the radius after a product (`BallBackend.mm`, conclusion 3).

**Computes.** h = a, l = 0, r = 0. Nothing is rounded.

**Why.** |x − (h+l)| = 0 for x = h, and |0| ≤ u|h|.

**Used by.** `cells/band_closing.py:47, 49, 63, 64, 334, 342, 530`; `cells/cell_form.py:100, 389, 719, 723, 818, 1072, 1359`; `cells/cell_geometry.py:360`; `cells/elimination.py:175, 176, 213, 214, 272, 468`; `cells/field_products.py:55`; `cells/suprema.py:222`. Three kinds of data come in:
- proposals, whose quality is tested later: `cells/band_closing.py:47, 63`, `cells/elimination.py:175, 213, 272, 468`, `cells/cell_form.py:389`, and the numbers W at `cells/band_closing.py:530`, tested at `:493-496`;
- exact matrices of the method: unit matrices, selections of unknowns, curl matrices, rounded-up coefficients, closing matrices;
- data of the program: fields (`cells/suprema.py:222`, `cells/field_products.py:55`), ports (`cells/cell_form.py:100`), hold columns (`cells/cell_form.py:1072`). No finite test is needed for the enclosure, because of conclusion 2.

**Open.** Nothing.

## `BallBackend.scale` (lines 220-226)

**Assumes.**
- c is a whole number, a fraction, a double, a complex pair of doubles or an `Exact` (a pair of fractions). A double means its exact value. *Test: `arith/balls.py:111-120`; for another type, for infinity and for "not a number" Python raises an error. The cells do not catch this kind of error (`cells/block_leaves.py:36`), so the job ends.*
- The ball matrix X encloses A. *Caller: all calls below.*
- The arrays of X are not changed before the result is evaluated. *Caller: in all calls below the result is evaluated in the same statement or a few lines later (`cells/cell_form.py:195-197, 549-555`; `cells/cell_geometry.py:779-798`; `cells/band_closing.py:181-182`), and nothing in between writes into X; read once.*
- If c = 0, X has two axes. *Otherwise the call stops with an error.*

**Concludes.** The one output is a ball matrix, an expression, that encloses c·A. It is complex if X is complex or c has an imaginary part that is not 0; for c = 0 it has the type of X. X keeps its values.
- c = 0: exact zeros with radius 0, also where X claims nothing. This is right, since 0·x = 0.
- c = 1: X itself, the same object. c = −1, i, −i: signs are changed and parts are exchanged, without rounding; r stays, and a radius or a word that is not finite stays so.
- All other c: if the radius of the result is finite, then so are r and h of X. If a part of c is too large for a double, the evaluation stops with an error of Python and there is no result.

**Computes.** Exact object: c·x for each entry. For c not in {0, ±1, ±i} the number c is first stored as a ball (h_c, l_c, r_c) with an exact fraction as control (`arith/balls.py:203-220`). A purely imaginary c = i·t is treated as t, then the parts are exchanged. Then `ball_mul` (`arith/kernels/balls.cuh:125-162`): h and l come from the rounded products of the words, and

r' = RU(A·RU(C·κ + r_c) + RU(RU(C + r_c)·r + 2⁻¹⁰⁰⁰)),

where A = RU(|h|·(1+2⁻⁵²)), C the same for h_c, |h| = |Re h| + |Im h| (rounded up) for complex numbers, and κ = 2⁻¹⁰², or 2⁻¹⁰³ if one factor is real. The two factors stand in the order that the generated kernel gives them (`arith/balls.py:560-562`, `arith/kernels/balls.cuh:147`). In the other order (h, r) and (h_c, r_c) change places in the formula for r'; this happens for example if X is real and c is complex. The shorter way for powers of two (`arith/balls.py:404-409`) is not taken from here: line 223 marks c as simple only if |Re c| + |Im c| = 1, and the shorter way asks in addition for a real c, so only ±1 is left. For other marked numbers, for example 3/5 + 2i/5, the mark changes nothing in the value.

**Why.** Let x be the number that an entry (h, l, r) of X encloses. Line 223 changes only the mark of c, not its value.
- *c = 0.* 0·x = 0, and (0, 0, 0) encloses 0 (`BallBackend.zeros`).
- *The other cases.* `Exact` declines the product with a ball, so Python calls `Ball.__mul__` (page of `arith/balls.py`), whose exact value is c·x in each branch.
- *c = 1:* the object X. *c = −1:* `ball_neg` gives (−h, −l, r), which encloses −x. *c = i, −i:* X or −X, then `ball_times_i`, which only exchanges the parts and changes one sign; i·(−x) = −i·x. All these functions keep r and round nothing.
- *c real.* The generated kernel holds a ball around c with |l_c| ≤ u|h_c| (`FusedKernel.__init__`, conclusion 3; `rational_to_ball`). The entry of X has a small low word, as part of "encloses". So conclusion 3 of `ball_mul` holds: the result encloses c·x. By its conclusion 1 a finite r' means that r and all high words of the entry are finite.
- *c = i·t.* As for the real number t, then `ball_times_i`, which keeps the radius and the claim about it.
- *c with two parts that are not 0.* The constant is a complex ball. Each part has |l_c| ≤ u|h_c|, and r_c is at least the sum of the two errors. So it encloses c, and `ball_mul` for a complex factor gives the same two claims.
- *κ.* 2⁻¹⁰³ = 8u² pays the error (6+3u)u² of a product with a real factor, 2⁻¹⁰² = 16u² the error (13+20u)u² of a complex one; 2⁻¹⁰⁰⁰ pays the losses near 0 (page of `arith/kernels/balls.cuh`).

That the stored result has these balls is `BallBackend.evaluate`, conclusion 1. ∎

*Why "small" cannot be replaced by |l| ≤ 2u|h| in both factors:* take, in hexadecimal, a = (0x1.0000000000002p+0, 0x1.0000000000002p-52, 0) and b = (0x1.fffffffffffffp+1, 0x1.f534f97afb96ap-51, 0). Both have |l| ≤ 2u|h|. The product is stored as h = 0x1.0000000000003p+2, l = 0x1.ea69f2f5f72d8p-52, r = 0x1.0000000000006p-101. The exact product of the two numbers h+l is 1.218·r away from it. (I followed the steps with exact fractions.)

**In Lean.** `arith.backends.BallBackend.scale.contract` (`Audit/arith/backends.lean`; the model stands in `Audit/Common/MatrixCalls.lean`): the result encloses c·X, for a fraction and for a pair of fractions, with 0, ±1 and ±i among them. The exact zeros for c = 0, and the copies without rounding for ±1 and ±i, are part of the definition. For a pair whose second fraction is 0 (also for c = 0) the model returns a complex matrix also for a real X, where the program returns a real one; the values are the same. `BallBackend.scale.contract_radius` (same file): for a factor c other than 0 a finite radius of the result shows that the radius of X was finite; for c other than 0, ±1, ±i it also shows that the high words of X were finite.

**Used by.** `cells/band_closing.py:308, 529`; `cells/cell_form.py:195, 196, 254, 497, 499, 549, 550, 553, 586, 587, 593, 614, 684, 685, 727, 1097`; `cells/cell_geometry.py:665, 669, 678, 725, 767, 768, 769, 773, 779, 795, 796`; by a short name `cells/band_closing.py:106, 107, 108, 125, 127, 141, 145, 181`; `cells/cell_form.py:422, 423, 428, 429, 432, 438, 439, 445, 447, 448, 450`; `cells/cell_geometry.py:463, 464, 465, 521, 522`. Also `checks/selftest_stage.py:919`, only a test.

**Open.** Nothing.

## `BallBackend.evaluate` (lines 228-229)

A pass to `evaluate` of `arith/balls.py:455-492`. The section stands here because the contract of `closing_factor` names this function as supplier.

**Assumes.**
- X is a ball matrix or an expression made from ball matrices with the operations of `arith/balls.py`, and each of these encloses its matrix. *Caller: all calls below.* For sums and differences of two terms of one type |l| ≤ 2u|h| is enough in place of "small" (`ball_add_RR`, `ball_add_CC`). If one term is real and one complex, the imaginary part is only copied, and it keeps the low word that it had.
- The arrays of these ball matrices were not changed since the expression was made. *Caller: all calls below; read once.*

**Concludes.** The output is the same object X; from now on it is stored: an expression gets three new arrays. If X was stored before, nothing happens. An expression without any entry stops the call with an error, because the card refuses the empty job (`arith/balls.py:640, 673`, by reading).
1. It encloses the exact value of the expression in each place. (The high word of a sum can overflow beside a finite radius. `ball_add_RR` in `arith/kernels/balls.cuh`, conclusion 3, covers this.)
2. For a sum or a difference P ± Q: where the radius of the result is finite, the radii of P and Q are finite, and so are their high words. One exception: if one of the two is real, the imaginary part of the other is copied, and only the radius and the real part are covered.

**Computes.** The exact expression. For a sum: the words of the two pairs are added with their rounding errors, and r' = RU(RU(|h_P| + |h_Q|)·2⁻¹⁰⁴ + RU(r_P + r_Q)) (`arith/kernels/balls.cuh:86-112`). For the other operations see the page of `arith/kernels/balls.cuh`.

**Why.** `Ball.evaluate` (`arith/balls.py:301-304`) does nothing for a stored ball matrix. Otherwise it calls `evaluate` with X as the only target. The contract of that function (page of `arith/balls.py`) gives:
- *stored in place, new arrays:* its conclusion 1. *Conclusion 1 here:* its conclusion 2.
- *No entry:* the kernel is asked for with 0 blocks; the start should be refused, and then the test at `arith/balls.py:673` stops the call. If it were not refused, the three arrays would be empty, which is right too.
- *Conclusion 2.* P − Q is formed as P + (−Q). `ball_neg` keeps r, and −h is finite exactly if h is. The last operation is then `ball_add`. By conclusion 1 of `ball_add_RR` a finite r' means that both radii and all high words that enter r' are finite. If P and Q have the same type, these are all high words. If one is real and one complex, r' contains only the real high words (`ball_add_CR`); this is the exception.

The size |l| ≤ 2u|h| is enough for a sum of two terms of one type by conclusion 2 of `ball_add_RR`: the new low word is at most u times the new high word. ∎

**In Lean.** `arith.backends.BallBackend.evaluate.contract` (`Audit/arith/backends.lean`): conclusions 1 and 2 for P + Q and P − Q of two stored ball matrices, of any types. Conclusion 1 there asks that P and Q enclose in the full sense. The model adds entry by entry with one `ball_add`, after `ball_neg` for a difference (by reading). Conclusion 1 for any
expression of the operations: `arith.backends.BallBackend.evaluate_expr.contract` (`Audit/arith/BackendsExpr.lean`);
the model is `BallExpr.eval` at each place (by reading).

**Used by.** `cells/band_closing.py:48, 64, 308, 529, 530, 544`; `cells/cell_form.py:152, 197, 254, 359, 497, 554, 555, 585, 592, 593, 598, 608, 614, 647, 675, 684, 726, 727, 826, 962, 1179, 1218`; `cells/cell_geometry.py:159, 630, 725`; `cells/elimination.py:176, 179, 214, 223, 452, 478, 508, 510`; by a short name `cells/band_closing.py:106, 107, 108, 125, 130, 141, 145, 182`; `cells/cell_form.py:422, 423, 428, 432, 438, 445, 447, 448, 450`; `cells/cell_geometry.py:387, 392, 401, 405, 424, 434, 438, 441, 442, 449, 450, 461, 463, 464, 465, 472, 480, 487, 494, 498, 501, 503, 508, 511, 521, 522, 531, 537, 542, 551, 659, 665, 669, 678, 689, 763, 767, 768, 769, 773, 798`; handed on to `curl_of` at `cells/cell_geometry.py:559, 676`. Also inside this file.

**Open.**
- **Not in Lean.** That an expression without any entry stops the call is not in Lean; the model has a result there.
- **Not in Lean.** Terms that enclose only in the weaker sense, which the first assumption allows for sums of one type, are not in the Lean theorem.

## `BallBackend.view` (lines 231-232)

Applies one rearrangement f to the three arrays h, l, r of X and gives the result as a ball matrix without gaps in memory. If X is an expression, it is evaluated first. *Assumption:* f treats all three arrays alike: each place of the result takes one fixed place of the input, possibly with the complex conjugate, or is 0. *Caller:* in all calls below f selects, transposes, repeats, reshapes or conjugates. The only function that also adds is `_hermitian_lower` (`cells/elimination.py:44-46`, used at `:165, 306`); there one of the two summands is always 0, so nothing is rounded. Then each ball is copied with its radius, and the result encloses the matrix that the same rearrangement makes from A. *Memory:* if f gives a part without gaps, the result is not a copy but the same memory. `cells/cell_form.py:847-849` adds into such a part and so changes the matrix from which it was taken. This is harmless: the matrix is made in the same call (`:808`), it is not in the store, and each of its rows is used for one mode only (`:839-851`).

**Used by.** `cells/band_closing.py:227, 243, 528`; `cells/block_leaves.py:408, 426`; `cells/cell_form.py:195, 196, 225, 238, 254, 260, 261, 273, 274, 290, 358, 359, 394, 455, 482, 496, 547, 680, 719, 721, 723, 727, 730, 736, 815, 847, 849, 876, 937, 940, 946, 959, 979, 980, 1014, 1073, 1087, 1089, 1091, 1092, 1094, 1101`; `cells/cell_geometry.py:233, 236, 267, 274, 275, 687, 688, 796`; `cells/elimination.py:165, 179, 306, 365, 383, 386, 408, 505, 507`; `cells/field_products.py:56, 61`; by a short name `cells/band_closing.py:96, 102, 119, 120`; `cells/cell_geometry.py:388, 393, 394, 478, 483, 487, 488, 547`. Also inside this file.

## `BallBackend.as_complex` (lines 234-237)

**Assumes.**
- X encloses A. *Caller: all calls below.*

**Concludes.** The one output is a complex ball matrix that encloses the same A. If X is complex, it is X itself. If X is real, h, l, r are the same and the imaginary parts of h and l are 0. No word is rounded. So each further property of the words stays, for example |l| ≤ 2u|h| where only this is known. This matters at `cells/block_leaves.py:429`, where the ball matrix was not made in this file.

**Computes.** (h, l, r) → (h + 0i, l + 0i, r).

**Why.** The distance of x + 0i to h + l + 0i is |x − (h+l)| ≤ r, and 0 is a small low word for 0.

**Used by.** `cells/block_leaves.py:429`; `cells/cell_form.py:897`; `count/geometry_stage.py:54`; `arith/backends.py:334`. The callers use that the balls are the same.

**Open.** **Not in Lean.** There is no Lean theorem for this section.

## `BallBackend.product` (lines 239-242)

**Assumes.**
- a and b hold the rows of two ball matrices, turned into whole numbers by `IntegerOperand` (`arith/balls.py:797-816`): A with n_a rows, B with n_b rows, each of length K. The ball matrices enclose A and B; for the low words |l| ≤ 2u|h| is enough in place of "small". *Caller: `product_nt`, the only one (lines 261, 269).*
- Both were made with the same table of moduli, and their numbers of bits fit it. *Test: `arith/residue_product.py:419-420`.* `product_nt` makes both with b bits and the table for 2b bits.
- K ≥ 1. *Caller: for K = 0 `product_nt` returns zeros itself (`arith/backends.py:265`). The tiled path (from line 251, for more than about 216,000 rows) stands before this test and does not test K.*
- Both have the same length K. The test at `arith/residue_product.py:419` compares K only after rounding up to a multiple of 128. *Caller: `product_nt`, assumption 2.*
- The tables of moduli fit the number of bits b, for real and for complex matrices, and so does the table for 40 bits of `ball_product_sharp`: moduli, weights and digits are those that the kernels need, the product of the moduli is large enough for factors of b bits, and no two moduli share a channel. *Supplier: `ModuliPlan.__init__` (tests of 135-143), `device_struct` and `channel_table`, on the page of `arith/residue_product.py`. The tables are made by `moduli_plan` at `arith/backends.py:255, 268, 278` and `arith/balls.py:872`. The objects that multiply have b = 64, 80 or 100.*
- No report. *Test: `raise_if_fault` (`arith/residue_product.py:252-259`) after the calls: `cells/suprema.py:249, 268`; `cells/elimination.py:203, 249`; `cells/block_leaves.py:377, 435`; `cells/block_zero.py:423, 476`; `count/geometry_stage.py:61`. A pass means that the word is 0.* The word shows every report since it was last cleared, because:
  - all kernels here run on the default stream, one after the other (for the one kernel that Triton starts, `arith/residue_product.py:436`, this is *specification: `Assumptions.md`, section 8, L18; source of Triton 3.5.1 and PyTorch 2.9.1*; that its sums are exact: L13 there; it does not write the word). The only second stream of the cells (`cells/block_leaves.py:277`) copies finished matrices to the host (`:82-102`) and does not touch the word;
  - reading the word is a copy on the same stream, so it comes after all kernels before it;
  - in these files the word is cleared only by `raise_if_fault`, which then raises an error, and by `reset_after_fault` (`cells/block_leaves.py:282-292`) after a failure.

**Concludes.** The one output is an expression: a ball matrix with n_a rows and n_b columns that encloses the matrix with entries Σ_k a_ik·b_jk, that is A·Bᵀ. **There is no complex conjugation.** Moreover |l| ≤ u|h| in each part with finite h, and where the radius is finite, all high words are finite. If there is no report, all high and low words of both operands are finite; and all their radii are finite if the switch `sharp` is on, or if the radii of the result are finite.
Both values of `sharp` are covered. It is on, except for the two objects made at `cells/elimination.py:464-467`.
*After a report or a failed test* the results are not used: `cells/block_leaves.py` catches the error at :304, 339, 378, 394, marks the blocks as failed and empties the stores if the word was set (:282-292). The catch at :249 does not clear the word. It surrounds only the choice of the data of a block (`cells/leaf_data.py:248-409, 411-468`), and no ball product runs there. That file uses balls only in `cell_suprema` (:52-67), which only `cells/suprema_stage.py:51` calls; a block reads the finished numbers (:83).

**Computes.** Exact object: Z_ij = Σ_k a_ik·b_jk.
- Each row is multiplied by a power of two and rounded to whole numbers. The product of the whole numbers is formed without error modulo small primes and turned back into h + l (`arith/residue_product.py`).
- The rounding of the rows costs at most E_ij = row1_i·col1_j + row2_i·col2_j (`error_bound`, `arith/residue_product.py:536-545`), where col1 bounds the length of the row of B and row2 that of A, and row1 and col2 bound the rests that were rounded away.
- `sharp` on (`arith/balls.py:863-888`): a second product, with 40 bits and rows of length 2K, gives R_ij ≥ Σ_k [|a_ik|·r^b_jk + r^a_ik·(|b_jk| + r^b_jk)], where a, b are the stored centres. Radius: R + 2·2⁻¹⁰⁵|h| + E for real and R + 2·2⁻¹⁰⁵|h| + √2·E for complex numbers, rounded upwards. The term 2⁻¹⁰⁵|h| comes twice, once from each of the two calls of `ball_widen` (lines 884, 887 there); |h| = |Re h| + |Im h| for complex numbers.
- `sharp` off (`arith/balls.py:831-842`): the lengths ρ^a_i, ρ^b_j of the rows of radii are added to E. Radius: (row1_i + ρ^a_i)·col1_j + (row2_i + ρ^a_i)·(col2_j + ρ^b_j) + 2⁻¹⁰⁵|h|, rounded upwards, with the factor √2 for complex numbers.

**Why.** The function only chooses between two functions of `arith/balls.py`. Their contracts are on that page.
- *`sharp` on:* `ball_product_sharp`. It asks for more than the assumptions above in three points. No operand is read as real rows: line 245 does not set this option. |l| ≤ 2u|h| in the operands: part of "encloses" ((B1), page of `arith/kernels/balls.cuh`). The arrays of the two ball matrices are not changed since the operands were made: lines 261 and 269 make them in the same expression, except the right operand of 261, made at 259; until its last use only the new matrix `result` is written (263). It concludes that the result encloses Σ_k a_ik·b_jk, that |l| ≤ u|h|, and that without a report all entries and all radii of both operands are finite.
- *`sharp` off:* `ball_product`, with the same conclusions, but the radii of row i of A and row j of B are finite only if the radius at (i, j) is. If all radii of the result are finite, this covers every row, because each operand has at least one row (otherwise the start for it is refused).
- *The words of the operands are finite without a report in both cases:* the norm of each row contains |h| + |l| of each entry, and a norm that is not below 10¹⁰⁵ sets bit 1 (`to_integers`, page of `arith/residue_product.py`; `IntegerOperand.__init__`, conclusion 1).
- *Finite high words of the result.* In both cases the last operation is `ball_widen`. Its radius contains 2⁻¹⁰⁵·Σ|h|, so a finite radius means finite high words (its conclusion 1). ∎

**In Lean.** `arith.backends.BallBackend.product.contract` (`Audit/arith/backends.lean`; the steps are in `Audit/Common/MatrixCallsLong.lean`): the conclusions above for K ≥ 1 and factors that enclose in the full sense. `BallBackend.product.contract_low`: the same conclusions for factors that enclose only in the weaker sense. A factor needs to do this only if all its high words are finite, because otherwise there is a report. Both theorems assume that the tables of moduli fit (`BackendFits`, 24 ≤ b ≤ 124). `arith.MatrixCallsLow.backendOf_fits` (`Audit/Common/MatrixCallsLow.lean`) derives this for every such b and any lists of moduli that `choose_moduli` returns, for a Lean description of the tables of `device_struct`. Such lists are shown to exist for b ≤ 110 (`exists_backendOf`), which covers the 64, 80 and 100 bits of the program. That the program builds what this description says is by reading; see `ModuliPlan.device_struct`, Open. The operands are those of a model of `IntegerOperand`, written by reading. For a run without a report see `BallBackend.product_nt`.

**Used by.** `arith/backends.py:261, 269`.

**Open.** Nothing.

## `BallBackend.product_nt` (lines 247-287)

**Assumes.**
- X encloses A (n_a rows), Y encloses B (n_b rows). For the low words |l| ≤ 2u|h| is enough in place of "small", as in `BallBackend.product`; `mm` needs this for the pair of `cells/elimination.py:207`. *Caller: `mm` (297), `hm` (309), `cells/elimination.py:470` (twice), `:479`.*
- X and Y have the same number K of columns. *Caller: the same four; `mm` and `hm` hand it on to their callers. All calls are gone through under "Equal lengths" below.*
- Both have their arrays l and r, and rows without gaps. *Test: `arith/residue_product.py:338-345` for the layout of h and l, and through `:350` for that of r. That l and r are there: all functions of this file return all three arrays; `cells/elimination.py:470, 479` hands over evaluated results.*
- The number of rows is small enough for 32-bit indices, and 24 ≤ bits ≤ 124. *Test: `arith/residue_product.py:373-374`.* The bits are 64, 80 or 100.
- No report. *Test: as for `BallBackend.product`.*
- `lower` is off. *Caller: no call sets it. `hm` has the same switch, and none of its calls sets it either.*

**Concludes.** The one output is a ball matrix, already evaluated, that encloses A·Bᵀ, **without complex conjugation**, with n_a rows and n_b columns. It is complex if X or Y is. X and Y keep their values. |l| ≤ u|h| in each part with finite h, and where the radius is finite, all high words are finite. If there is no report and the radii of the result are finite, then all words and radii of X and Y are finite (for K ≥ 1 and at least one row in each).
- *Both real or both complex, at most `rows` rows each:* one `product`.
- *Both real or both complex, more rows:* the result is cut into blocks of at most `rows` × `rows`. Each block is one `product`. The blocks do not overlap and cover everything.
- *K = 0:* exact zeros, radius 0. (With more than `rows` rows and both of one type the call stops with an error instead, because the card refuses the empty job.)
- *X or Y without a row, K ≥ 1:* either the card refuses the empty job and the call stops, or, if both are of one type and the other one has more than `rows` rows, the loops do nothing and the result is empty, which is right.
- *X complex, Y real:* the transpose of the next case, since A·Bᵀ = (B·Aᵀ)ᵀ.
- *X real, Y complex:* the real and the imaginary part of each row of Y become two real rows, each with the radius of Y. One real `ball_product_sharp`, whatever the switch `sharp` says. Then the two columns are joined to one complex column.
- *`lower` on would be wrong as an enclosure:* the blocks above the diagonal are not computed and stay 0 with radius 0. No certified call takes it.

**Computes.** Exact object: Z = A·Bᵀ.
- `rows` = the larger of 256 and the largest multiple of 256 that is ≤ ⌊2.5·10⁹/(90·max(K, 128))⌋.
- In the real-complex case: r = RN(RN(r₁ + r₂)·(1+2⁻⁵¹)), with r₁, r₂ the radii of the real and of the imaginary part.

**Why.** `lower` is off. Let a_ik, b_jk be the exact entries. Each case gives Z_ij = Σ_k a_ik·b_jk.
- *One type, more than `rows` rows.* The starts are 0, `rows`, 2·`rows`, … in both directions. So the place (i, j) lies in exactly one block, the one that starts at `rows`·⌊i/`rows`⌋ and `rows`·⌊j/`rows`⌋. This needs only `rows` ≥ 1; its exact value plays no role. A part of the rows of X or Y is a ball matrix that encloses the same part of A or B (`Ball.__getitem__`), and K is the same. So the block is right by `BallBackend.product`, and line 263 copies each ball as a whole, with its three numbers, into new arrays of the same type.
 *Finite.* If all radii of the result are finite, so are those of the blocks. Each row of X and of Y occurs in a block, if both have a row. So the claim follows from `BallBackend.product`.
- *K = 0.* The sum without terms is 0, and (0, 0, 0) encloses it.
- *One type, few rows.* `BallBackend.product`.
- *X complex, Y real.* The next case gives the enclosure of B·Aᵀ. Its entry (j, i) is Σ_k b_jk·a_ik = Z_ij. The transposition in line 271 moves whole balls and does not conjugate.
- *X real, Y complex.* `split` turns the array of shape (n_b, K, 2) into (n_b, 2, K) and then into 2n_b rows: row 2j holds the real parts of row j of Y, row 2j+1 the imaginary parts, in the same way for h and l. The radii of row j are used for both rows. By `ball_re_C` and `ball_im` (page of `arith/kernels/balls.cuh`) the triples (part of h, part of l, r) enclose Re b_jk and Im b_jk. Now both factors are real, with equal K, and the operands are made in the expression of the call (280). So `ball_product_sharp` gives balls (h₁, l₁, r₁) around Σ_k a_ik·Re b_jk = Re Z_ij in column 2j and (h₂, l₂, r₂) around Im Z_ij in column 2j+1, since a_ik is real. `join` makes them the two parts of the entry (i, j).
 *Radius.* r₁ and r₂ are ≥ 0, +∞ or "not a number". Let p = RN(r₁ + r₂) and r = RN(p·(1+4u)); 1 + 2⁻⁵¹ = 1 + 4u is a double. If r is finite, then r₁, r₂ and p are finite. Put s = r₁ + r₂. If s ≤ 2⁻¹⁰²¹, the sum is exact, p = s, and r ≥ p, since rounding keeps the order and p is a double. Otherwise p ≥ (1−u)s > 2⁻¹⁰²², and r ≥ (1−u)²(1+4u)s = (1 + 2u − 7u² + 4u³)s > s. So r ≥ r₁ + r₂ ≥ (r₁² + r₂²)^(1/2), which bounds the distance of Z_ij from the midpoint. As r₁ and r₂ are finite, h₁ and h₂ are finite (`ball_widen`, conclusion 1), and |l| ≤ u|h| in both parts. So the complex ball encloses Z_ij. If r is not finite, nothing is claimed.
 *Finite operands.* Without a report all words and radii of X and of the split Y are finite (`ball_product_sharp`), hence those of Y. ∎

**In Lean.** `arith.backends.BallBackend.product_nt.contract` (`Audit/arith/backends.lean`): the enclosure of A·Bᵀ, the small low words and what a finite radius says, for all four pairs of types and all sizes, with `lower` off, under the assumption on the tables of `BallBackend.product` (`BackendFits`). `product_nt.contract_low`: the same for factors that enclose only in the weaker sense, as at `cells/elimination.py:207`. Again a factor needs this only if all its high words are finite. The equal K is built into the types; its supplier is the list under "Equal lengths". `product_nt.has_result`: there is a result if K ≥ 1 or neither matrix has more than `rows` rows. `product_nt.clean_run`: for 24 ≤ b ≤ 110 there are tables that meet `BackendFits` with which there is a run without a report on two real matrices of zeros, with rows of the same length K ≥ 1 and at most `rows` rows each, with `sharp` off. No run without a report is shown for complex factors, for other entries, for more than `rows` rows or with `sharp` on.

**Used by.** `arith/backends.py:271, 297, 309`; `cells/elimination.py:470, 479`.

**Equal lengths.** The program does not test K exactly on this way. The test compares after rounding up to a multiple of 128, and in the second product the same for 2K. 129 and 192 pass both; the shorter rows would count as filled with zeros, and the result could be wrong without a report. The short way compares exactly (`arith/balls.py:1082`), and `mm` always takes it for K ≤ 100. In all calls the two numbers are equal by construction. A test of equality in the program would make this list unnecessary. Put n_S = (Q+1)², n_V = Q², and N_j = n_y + n_ξ + n_x for the mode j. S_j, V_j, Ω_j have 9n_S, 3n_V, 3n_S rows and N_j columns (`cells/cell_geometry.py:557-560`); `OmV` is Ω_j above V_j (`cells/cell_form.py:396`). In this list a line number without a file belongs to `cells/cell_form.py`, except where the item names another file at its beginning.
- *`cells/cell_form.py`, a matrix times itself, or two parts of one matrix:* `:233, 235, 483, 733, 738, 992, 998, 1097`. At `:247, 248` both factors are cut from the matrices that `:225` joins side by side; `torch.cat` refuses unequal numbers of rows.
- *One factor is given K rows by `reshape` or by its table:* `:261, 394, 719, 723` (K = 9), `:831, 834` (one row for each harmonic of the same list), `:1072` (hold degree + 1); `cells/band_closing.py:96` (K = 3); `cells/field_products.py:55, 56` (degree + 1); `cells/suprema.py:223, 224`.
- *Sizes of modes:* `:359` (n_y; it is the same for k and −k, `cells/cell_geometry.py:304-349`). `:497-499`: `LG_low` is 9n_S × 3n_V, `S_mult` is 3n_S × 3n_S, with S_j, V_j, Ω_j or their products with port columns. `:598, 599, 634, 681, 684, 685`: the same tables, joined over one list of harmonics or of pairs in the same order; `:634` has K = 3n_S + 3n_V. `:850`: 9n_S + 3n_V. `:979, 1025`: 3n_S + 3n_V rows chosen by the masks. `:1087`: 9n_S. `:1100`: 3n_S.
- *Port columns w_j:* they are filled up to N_j rows (`cells/cell_form.py:96-100, 1382-1383`). `:576, 578, 608, 614, 644, 647, 671, 675, 689, 1159, 1172`, and `cells/band_closing.py:541` (the sum of the N_j over one list of modes; shown on the page there).
- *Rows of a mode:* `:1164, 1175, 1178, 1179, 1205, 1213, 1218`. K is the order of a closing matrix, at most 91 (`checks/side_conditions.py:462`: degree q ≤ 6). So these are short products, and a port matrix u_i of a wrong length is refused.
- *`cells/band_closing.py`:* `:48, 64` (page there); `:125-127, 141, 142, 145` (the tables above; `LG_r`, `LG_v` are 3n_S × 9n_S); `:504, 516, 530` (parts of C and Y, which have the same rows, `:451-452`; page there, `Closings.close_sources`). The lines `:165, 167, 242, 251, 268, 272` need ports on the band. *Data check `checks/mode_rule.py:65`: there are none.* At `:242, 268, 272` the lengths would be equal all the same (page there, `BandTerms._band_port_terms`). At `:251` this is not shown, and a wrong length of u_i would not be noticed; but the line is not reached.
- *`cells/elimination.py` and `cells/cell_geometry.py`:* their pages say it for all their calls.

**Open.**
- **Not in Lean.** The stops with an error for empty jobs (K = 0 with more than `rows` rows; a factor without a row) are not in Lean. They are by reading.
- **Not in Lean.** What is said about `lower` on is not in Lean. No call sets it.

## `BallBackend.mm` (lines 292-297)

**Assumes.**
- X (M rows, K columns) encloses A; Y (K rows, N columns) encloses B. *Caller: all calls below.*
- The number of columns of X is the number of rows of Y. *Test on the short way: `arith/balls.py:1082`, `:1034`. On the long way: caller,* see `BallBackend.product_nt`, "Equal lengths".
- *Low words.* The two-pass sum and the long way need only |l| ≤ 2u|h|. The one-pass sum (N > 2,000,000) needs small low words, and the test before it (`arith/balls.py:1010-1020`) accepts 2u|h|. *Caller: a factor made by the functions of this page is small, because each of them concludes "encloses" and starts from `data` (l = 0) or `table`. This is so for all factors in `cells/cell_form.py`, `cells/cell_geometry.py`, `cells/band_closing.py`, `cells/field_products.py` and `cells/suprema.py`. Only `cells/elimination.py:207` makes a factor for which 2u|h| alone is known, a pair with radius 0. It enters the products at `:214` and `:223`. At `:223` N is at most 4096. At `:214` N is the order of a matrix on the card. By memory it is below 2,000,000, since such a matrix would need 40·4·10¹² bytes. (The pairs with radius 0 made at `:290` enter only `short_product_batch`, `:278, 523`, which always takes the two-pass sum.)* No factor of `hm` is such a pair.
- No report. *Test: as for `BallBackend.product`.*

**Concludes.** The one output is a stored ball matrix with M rows and N columns.
1. It encloses A·B. Where the radius is finite, |l| ≤ u|h| in each part with finite h. It is complex if X or Y is.
2. X and Y keep their values.
3. *What a finite radius says.* Let there be no report. If all radii of the result are finite and N ≥ 1, then all high words and radii of the **left** factor X are finite. The same holds for the right factor Y if M ≥ 1, except on the short way with N > 2,000,000.
4. *High words of the result.* Let there be no report. Where the radius of the result is finite, the high word is finite, again except on the short way with N > 2,000,000. There item 4 of the definition holds by the contract of `short_product_columns` (`arith/kernels/balls.cuh`). So 1 holds in all cases in the full sense.

The ways, all covered:
- *short way:* K ≤ 160, or K ≤ 100 if both are complex; or K < 2048 and M·K·N ≤ `smw`. Then `short_product` (`arith/balls.py:1071-1096`). It takes the two-pass sum. For N > 2,000,000 it takes the one-pass sum, which tests K < 2048 and M < 262144 (`arith/balls.py:1034`).
- *long way:* all other sizes. Then `product_nt` of X and Yᵀ.
- K = 0 always takes the short way, and the result is exactly 0. For M = 0 or N = 0 the result is empty, or, for K ≥ 2048, the card refuses the empty job and the call stops with an error (by reading).

**Computes.** Exact object: Σ_k a_ik·b_kj.
- *Two-pass sum* (`arith/kernels/short_products.cuh:99-310`). First M* = the sum of |h_a|·|h_b| and R* = the sum of |a|⁺·r_b + r_a·(|b|⁺ + r_b), both rounded upwards at each step, where |·|⁺ = RU(|h|(1+2⁻⁵²)). Then the products are added with their rounding errors to a number 1.5·σ, where σ is a power of two of at least twice the size of M*. Radius: RU(RU(σ·c_n + R*) + 2⁻¹⁰⁰⁰), with c_n = (n·f·w + 1)·2⁻¹⁰⁶ rounded upwards, n the number of terms, f = 2 if both are complex and else 1, w = 36 if both are real and else 72. If M* = R* = 0 the radius is 0. If M* = 0 and R* > 0, σ is left out. If M* ≥ 2¹⁰¹⁶ or M* is not a number, the radius is +∞. For K ≥ 64 and fewer than 200 tiles of 16 × 64 entries, the sum over k is cut into four parts, each with its own M*, R*, σ and n; the four results are added as balls (`arith/balls.py:967-980`, `arith/kernels/short_products.cuh:253-282`).
- *One-pass sum* (`arith/kernels/balls.cuh:343-411`): pairs of doubles are added one after the other. Radius: 0 if M* = R* = 0, else RU(M*·c + RU(R* + 2⁻¹⁰⁰⁰)), with c from `arith/balls.py:895-897`.
- *Long way:* see `BallBackend.product`.

**Why.** *Short way.* Conclusion 1 is the contract of `short_product` with `adjoint` off (page of `arith/balls.py`). It tests |l| ≤ 2u|h| and the equal lengths itself. K < 2²⁰ holds, since K < 2048 here. For N > 2,000,000 the low words must be small; see "Assumes".
*Long way.* The two calls of `view` only store X and Yᵀ without gaps. The rows of Yᵀ are the columns of Y. So `product_nt` gives A·(Bᵀ)ᵀ = A·B. Where the radius is finite, |l| ≤ u|h| in each part with finite h. Also here |l| ≤ 2u|h| in the factors is enough.
*Empty cases.* K = 0 is ≤ 100, so it takes the short way, which gives 0 with radius 0. M = 0 or N = 0 with K < 2048 has M·K·N = 0 ≤ `smw`, so the short way gives an empty matrix.
*Conclusion 2.* An expression is evaluated in place, with the same exact values; otherwise X and Y are only read.
*Conclusion 3.* For K = 0 there is nothing to show. Short way: a finite radius at (i, j) means that all high words and radii of row i of X are finite, and in the two-pass sum also those of column j of Y (`short_product`; for the two-pass sum this is conclusion 4 of `tile_product`, page of `arith/kernels/short_products.cuh`, also when the sum is cut into four parts). With N ≥ 1 every row i of X occurs, with M ≥ 1 every column j of Y. Reason: in the two-pass sum each h and r of both factors enters M\* or R\*, also next to a factor 0, because 0·∞ is not a number; then the radius is not finite. The one-pass sum leaves out the terms where h and r of the *left* factor are 0 (`arith/kernels/balls.cuh:353`), so there it says nothing about Y. Long way: `product_nt`, if M, N ≥ 1. If M = 0, X has no entry; and N ≥ 1 is assumed for X, M ≥ 1 for Y.
*Conclusion 4.* Two-pass sum: the radius is +∞ if M\* ≥ 2¹⁰¹⁶ or M\* is not a number. Otherwise all words are finite and |h| < 2¹⁰¹⁹ (page of `arith/kernels/short_products.cuh`, `tile_product`, conclusion 3; this includes the sum of the four parts). Long way: the radius contains 2⁻¹⁰⁵·Σ|h|, so it is finite only if h is (`product_nt`). ∎

**In Lean.** `arith.backends.BallBackend.mm.contract` (`Audit/arith/backends.lean`): all sizes and all four pairs of types, under the assumption on the tables of `BallBackend.product` (`BackendFits`). It gives the enclosure of A·B (conclusion 1) and conclusion 3. On the long way it also gives the small low words and the finite high words (conclusions 1 and 4). The short way is modelled with the switch value "two_pass". `BallBackend.mm.contract_words`: for factors that enclose in the full sense, where the radius is finite, |l| ≤ u|h| on both ways, and the high words are finite on the long way and, for N ≤ 2,000,000, on the short way. So conclusions 1 and 4 are in Lean as stated above. `BallBackend.mm.contract_low`: factors that enclose only in the weaker sense, for all sizes; on the short way it asks N ≤ 2,000,000. The result encloses A·B in the full sense. Where a radius is finite, the low words are small, the high words are finite, and so are the high words and radii of the row of X and the column of Y. The calls that need this have fewer columns (Assumes, "Low words"). `mm.has_result`: there is a result, if the one-pass sum passes its test where it is taken. The older stand-in `mm.placeholder` stays in the same file; no other Lean file of the library uses it.

**Used by.** `cells/band_closing.py:48, 64, 242, 251, 541`; `cells/cell_form.py:261, 359, 394, 497, 498, 499, 576, 608, 634, 644, 671, 675, 681, 719, 723, 831, 834, 850, 1072, 1159, 1164, 1172, 1175, 1178, 1179, 1205, 1213, 1218`; `cells/cell_geometry.py:267, 275, 631, 632, 659, 689, 690, 792`; `cells/elimination.py:176, 179, 214, 223, 280, 365, 366`; `cells/field_products.py:55, 56`; `cells/suprema.py:223, 224`; by a short name `cells/band_closing.py:96, 125, 126, 127, 141, 142, 145, 165, 167`; `cells/cell_geometry.py:294`. What they use: conclusion 1 everywhere; conclusion 3 in the tests |L·H·L* − I| < small (`cells/band_closing.py:48, 64`; `cells/elimination.py:176, 214, 280`).

**Open.**
- **Not in Lean.** The empty cases are in Lean only as an enclosure: that the result for K = 0 has radius 0 is not stated, and that the card refuses the empty job for K ≥ 2048 is by reading.

## `BallBackend.hm` (lines 299-309)

**Assumes.**
- X (K rows, M columns) encloses A; Y (K rows, N columns) encloses B. *Caller: all calls below.*
- X and Y have the same number K of rows. *Test on the short way: `arith/balls.py:1082`, `:1034`. On the long way: caller,* see `BallBackend.product_nt`, "Equal lengths".
- Low words and wide results: as for `BallBackend.mm`.
- No report. *Test: as for `BallBackend.product`.*
- `lower` is off. *Caller: no call below sets it.*

**Concludes.** The one output is a stored ball matrix with M rows and N columns that encloses A*·B, where A* is the conjugate transpose. Where the radius is finite, |l| ≤ u|h| in each part with finite h. It is complex if X or Y is. X and Y keep their values. X and Y may be the same matrix. The result is then not made exactly Hermitian: the stored words at (i,j) and (j,i) can differ. What a finite radius says is as in `BallBackend.mm`, conclusions 3 and 4, with X* as the left factor: its rows are the columns of X.
The ways, all covered: the short way if K ≤ 100 and M·N ≤ 2·10⁷, or if K < 2048 and K·M·N ≤ `smw`; otherwise `product_nt` of X* and Yᵀ. `lower` changes only the second way and is not covered; see there.

**Computes.** Exact object: Σ_k conj(a_ki)·b_kj. Steps and radius as in `BallBackend.mm`. On the short way the kernel itself changes the sign of the imaginary parts of X.

**Why.** *Short way.* `short_product` with `adjoint` on encloses Σ_k conj(a_ki)·b_kj, the entry (i, j) of A*·B. *Long way.* `BallBackend.adjoint` gives a ball matrix that encloses A*, stored without gaps; only signs and places change. The rows of Yᵀ are the columns of Y. `product_nt` does not conjugate, so it gives A*·(Bᵀ)ᵀ = A*·B. Its assumption of equal lengths is the equal number K of rows. The rest (empty cases, finite numbers, values kept) is word for word as in `BallBackend.mm`; K = 0 takes the short way here too, because then K·M·N = 0 ≤ `smw`. X and Y may be one matrix, since both are only read. ∎

**In Lean.** `arith.backends.BallBackend.hm.contract` (`Audit/arith/backends.lean`): the same as `mm.contract` for A*·B, all sizes, with `lower` off; the columns of X take the place of its rows. `BallBackend.hm.contract_words`: what `mm.contract_words` says, for A*·B; on the short way the high words are shown finite for N ≤ 2,000,000. `hm.has_result` as for `mm`.

**Used by.** `cells/band_closing.py:268, 272, 504, 516, 530`; `cells/cell_form.py:233, 235, 247, 248, 483, 497, 498, 499, 578, 598, 599, 614, 647, 684, 685, 689, 733, 738, 850, 979, 992, 998, 1025, 1087, 1097, 1100`; `cells/cell_geometry.py:238, 239, 240, 241, 242, 243, 631, 632, 659, 660, 689, 690, 772, 773, 779, 795, 796, 798`; `cells/elimination.py:192, 233, 370, 372, 374`.

**Open.**
- **Not in Lean.** Factors that enclose only in the weaker sense are not in the Lean theorem. No call of `hm` is known to need this (see `BallBackend.mm`, Assumes).
- **Not in Lean.** The empty cases are in Lean only as an enclosure, as for `mm`.

## `BallBackend.kron` (lines 311-314)

**Assumes.**
- X (r_a × c_a) encloses A, Y (r_b × c_b) encloses B. *Caller: both calls below hand over results of `BallBackend.table`.*
- X and Y are real, and all their words and radii are finite. *Contract of `BallBackend.table`, conclusion 2.* This is used only for |l| ≤ u|h| below.

**Concludes.** The one output is a stored ball matrix with r_a·r_b rows and c_a·c_b columns that encloses A⊗B: at the place (i·r_b + p, j·c_b + q), counted from 0, it encloses a_ij·b_pq. X and Y keep their values. |l| ≤ u|h| in each part with finite h. If X or Y has no entry, the call stops as in `BallBackend.evaluate`.

**Computes.** All products a_ij·b_pq with `ball_mul` (steps and radius as in `BallBackend.scale`), as a matrix with one row for each entry of X. Then the entries are put in their places, without rounding.

**Why.** *Products.* The two calls of `view` only change the shape: X becomes a column, with a_ij in row i·c_a + j, and Y a row, with b_pq in column p·c_b + q. The product of the column and the row has at (I, J) the product of entry I of the one and entry J of the other. Both tables are real. By `ball_mul_RR`, conclusion 3, it encloses a_ij·b_pq, since "encloses" contains small low words on both sides. The tables have only finite words and radii, so |l| ≤ 2u|h| holds in them, and conclusion 2 gives |l| ≤ u|h| in the product where h is finite.
*Places.* The matrix with r_a·c_a rows and r_b·c_b columns is read as an array with the four indices (i, j, p, q). The exchange of the two middle axes gives (i, p, j, q). Read as r_a·r_b rows and c_a·c_b columns, this entry stands in row i·r_b + p and column j·c_b + q. Each ball is moved as a whole. That is the place of a_ij·b_pq in A⊗B. ∎

**In Lean.** `cells.cell_geometry.kronT_encloses` (`Audit/cells/cell_geometry.lean`): for two results of `BallBackend.table`, which is how both calls form X and Y, the result of the model of `kron` encloses A⊗B. The model says that each entry is one `ball_mul`, at the place given above (by reading).

**Used by.** `cells/cell_geometry.py:575, 704`.

**Open.** **Not in Lean.** That |l| ≤ u|h|, that X and Y keep their values and that the call stops for an input without an entry have no Lean theorem.

## `BallBackend.accumulate` (lines 316-318)

A pass to `accumulate` of `arith/balls.py:1156-1181`. The section stands here because the callers in `cells/` use this name.

**Assumes.**
- The stored ball matrix S encloses T; X encloses A; f is an exact number of a kind that `scale` accepts. *Caller: all calls below.* For S the *weaker sense* is enough (|l| ≤ 2u|h| in place of "small"; top of the page `arith/kernels/balls.md`), and it is asked place by place: what is claimed for one place needs it only there. This matters at `cells/elimination.py:234`, where S is a pair stored with radius 0. There it is known only on and below the diagonal. The kernel also writes above the diagonal, inside the blocks of 3072 columns; for these places nothing is claimed. For X the full sense is asked, and all calls give it (list on the page `arith/kernels/balls.md`, `accumulate_kernel`, item 1).
- S is complex with rows without gaps. The index lists i, j have the lengths of the rows and columns of X, or are left out, and then X has the full size. *Test: `arith/balls.py:1163-1165`.* With the switch `adjoint`, X* stands for X.
- In i and in j no number occurs twice, and all are in range. *Test: `arith/balls.py:1168-1169` with `guard_indices`. It uses the three facts of `index_tensor`, or tests on the card and then reports; for the report see `BallBackend.product`.* On the second way the kernel is started before the report is read, so a wrong list could write outside S. Therefore the lists must be right by construction. *Caller:*
  - *`cells/cell_form.py:233`: the second list is a piece of the first. The first has the facts and is tested before the start.*
  - *`cells/cell_form.py:166, 167, 214`, called from `:687, 689`: pieces of the list of port columns. These are different places among the last `n_ports` before `n_x` (`port_matrices` on the page of `cells/columns.py`, conclusions 2 and 3; `_offsets` on the page of `cells/cell_form.py`).*
  - *`cells/band_closing.py:503`: pieces of a list that joins 0, …, `n_skel`−1 with different port columns; `n_skel` ≤ `n_x` − `n_ports`. The lines `:268, 270` are not reached (`checks/mode_rule.py:65`, no ports on the band).*
  - *`cells/elimination.py:193, 234`: pieces of 0, …, N−1. `:369, 372-374`: joined lists of different own modes and the added columns, sorted, and lists of rows moved by `n_x` (page of `cells/elimination.py`).*
- S and X do not share memory. No line tests it. *Caller: in all calls below X is a new product, a part or a multiple of one, or a matrix of the geometry, and S is a matrix that the caller keeps for this sum; read once.*

**Concludes.** Nothing is returned. The arrays of S are changed: at the places (i_p, j_q) S now encloses t + f·a_pq, or t + f·conj(a_qp) with `adjoint`. If S enclosed t only in the weaker sense, the result still encloses in the full sense, except where the entry of X is stored as exactly 0: such a place is not touched and keeps the sense that it had. All other places are unchanged. If f = 0 or X has no entry, nothing is done; then only type and length of the lists are tested, not their numbers. X keeps its values. All this holds if there is no report. After a report of a wrong list, places of S or memory outside S may be changed. The two sentences that follow also assume that there is no report. For a complex S, each place is unchanged, or in each part a finite new high word shows that both old words of that part were finite. Where the new radius at a listed place is finite, the old one was finite, and for f ≠ 0 so were h and r of the entry of X.

**Computes.** Exact object: T + f·A at the listed places. An entry of X with h = 0 and r = 0 is left out. For the others: the product with f by `ball_mul`, a change of the exponent if f is a power of two, or nothing if f = 1; then the sum (`arith/kernels/balls.cuh:443-464`). For a power of two the kernel has two versions, chosen by a global switch (`arith/balls.py`, `configure`): one keeps the low word of a very small number, the other sets it to 0. The contract of `ball_scale2` covers both.

**Why.** Line 318 hands on the six arguments in the same order. What S encloses afterwards, the unchanged places, f = 0 and an empty X are the contract of `accumulate` on the page of `arith/balls.py`. Its assumptions are those above and two more. S has all three arrays: by reading, each S comes from `BallBackend.zeros`, from `zero_strips` or from a leaf with three parts (`cells/elimination.py:230`), or is a part of one. X has fewer than 2³⁸ entries: *memory*, since they are different places of S, and 2³⁸ entries of 40 bytes are 10¹³ bytes. The weaker sense of S is covered there by the contract of `accumulate_kernel`, which is proved in Lean. (For real f, |l| ≤ 2u|h| would be enough for X too. This rests only on a proof by hand on that page, and no call needs it.)
*Old words.* A place that changes gets the result of `ball_add_CC`. A finite high word there shows that both old words of this part were finite (`pair_sum`, conclusion 1).
*Finite radius.* Let the new radius at a changed place be finite. The last step is `ball_add_CC`, so the old radius and the radius and high words of the second summand y are finite (its conclusion 1). If f = 1, y is the entry of X. If y comes from `ball_mul`, a finite radius of y means finite r and h of the entry (conclusion 1 there). If y comes from `ball_scale2`, finite radius and finite high words of y mean finite r and h (conclusion 3 there). An entry of X that is left out has h = 0 and r = 0, and the place keeps its old radius. The change of the sign for `adjoint` does not matter here. ∎
*A late report is a weakness of the program:* a wrong list, for example (5) for a matrix with 3 rows, would write behind the end of S, and after a caught failure `cells/block_leaves.py:282-292` does not empty the store of `index_tensor`. By the list under "Assumes" no call hands over a wrong list.

**In Lean.** `arith.backends.BallBackend.accumulate.contract` (`Audit/arith/backends.lean`; the model stands in `Audit/Common/MatrixCalls.lean`): for a complex matrix S and a real fraction f, without a report and with lists without repeats, the listed places enclose t + f·a and all other places are unchanged, if S and X enclose in the full sense. With `adjoint` one takes the adjoint of X for X; that the kernel does this is by reading. That nothing is done for f = 0 and for an empty X, and that a repeated number gives a report, is part of the definition. `BallBackend.accumulate.contract_place`, for the same S and f and with X in the full sense, says it place by place. A listed place encloses t + f·a in the full sense if it enclosed t so, and in the weaker sense if it enclosed t so. For f ≠ 0 it encloses in the full sense also after the weaker sense, unless the entry of X is stored as exactly 0. Each place is unchanged or has the property of the old words above. For f ≠ 0 a finite new radius shows a finite old radius and finite r and h of the entry of X.

**Used by.** `cells/band_closing.py:268, 477, 503, 519`; `cells/cell_form.py:152, 161, 166, 167, 187, 188, 189, 190, 204, 205, 206, 214, 233, 235, 253, 487, 489, 557, 558, 561, 578, 590, 831, 833, 849, 851, 994, 998, 1130, 1133`; `cells/elimination.py:193, 234, 369, 372, 373, 374`. Also `checks/selftest_stage.py:896-907`, only a test.

**Open.** **Not in Lean.** A complex factor f, and a real matrix S, are not in the Lean theorems. No call has either (by reading
the calls of "Used by"): every factor is a real fraction or a float taken exactly (`Exact.of`), and every S is complex (a real S would stop the call, test `arith/balls.py:1163`).
The factors `Exact(0, ...)` of `cells/cell_geometry.py`, `cells/band_closing.py:105-108` and `cells/cell_form.py:447-450`
go to `scale`, not to `accumulate`.

## `BallBackend.slice` (lines 320-321)

Gives the part X[a, b] for two ranges a and b, as a ball matrix: the three arrays are cut in the same way, nothing is rounded, so the part encloses the same part of A. If X is an expression, it is evaluated first. The result is not a copy: it uses the memory of X, and there may be gaps between its rows. One caller needs this: at `cells/band_closing.py:477` something is added into such a part, in order to change the matrix C itself. All other callers only read the part. *Assumption:* a and b are ranges, not index lists, for which PyTorch would make a copy. *Caller:* in all calls below they are ranges; only `cells/band_closing.py:477` depends on it.

**Used by.** `cells/band_closing.py:242, 251, 477, 504, 505, 516, 520, 541`; `cells/cell_form.py:186, 189, 190, 203, 206, 213, 214, 232, 253, 557, 558, 561, 590, 622, 623, 639, 661, 845, 846, 964, 1029`; `cells/elimination.py:192, 233, 366, 370, 371, 373, 394`.

## `BallBackend.adjoint` (lines 323-324)

Gives the ball matrix of the conjugate transpose: at the place (i, j) stand conj(h_ji), conj(l_ji), r_ji. Only signs and places change, so if X encloses A, the result encloses A*, and a finite radius stays at its entry. For a real X it is the transpose. The result is stored without gaps. The callers use only this. The one assumption, that X encloses A, is supplied by the callers. In a stack of matrices the last two axes are exchanged (`cells/elimination.py:278, 422`).

**Used by.** `cells/band_closing.py:48, 64`; `cells/cell_form.py:363, 616, 1103, 1161, 1166`; `cells/elimination.py:176, 214, 278, 280, 366, 391, 422`; `arith/backends.py:309`.

## `BallBackend.zeros` (lines 326-330)

Gives a ball matrix with m rows and n columns that encloses the zero matrix: h = l = 0 and r = 0, in three new arrays, complex if the switch `cx` is on (as it is if nothing is said), else real. No assumption. The callers use it in two ways: as an exact zero block, and as a new matrix into which they add or copy. For the second it matters that the memory is new and that the rows have no gaps (`BallBackend.accumulate` tests this).

**Used by.** `cells/band_closing.py:104, 245, 253, 451, 452, 542`; `cells/block_zero.py:222, 233`; `cells/cell_form.py:150, 159, 455, 808, 809, 1328, 1484`; `cells/cell_geometry.py:369, 603, 621, 626, 666, 710, 765`; `cells/elimination.py:99, 160, 220, 348, 349`; `arith/backends.py:225, 254, 266`.

## `BallBackend.cat` (lines 332-336)

Puts ball matrices together, one below the other (`dim` = 0) or side by side (`dim` = 1). If one of them is complex, the real ones are first made complex with `BallBackend.as_complex`. The three arrays are joined in the same way and the result is a new matrix, so nothing is rounded, and if each part encloses its matrix, the result encloses the joined matrix. *Assumptions:* each part encloses its matrix (*caller*), has all three arrays (true for all functions of this file), and the other sizes agree (*test* of PyTorch; otherwise an error). The callers use the order of the parts.

**Used by.** `cells/band_closing.py:106, 194, 227, 243, 252, 266, 542`; `cells/cell_form.py:225, 246, 311, 360, 396, 455, 622, 634, 669, 671, 681, 682, 726, 815, 845, 936, 979, 1014, 1025, 1100, 1197`; `cells/cell_geometry.py:618, 625, 707`; by a short name `cells/cell_geometry.py:386, 391, 392, 557, 558, 560, 658, 659, 660, 687, 688, 772, 773, 777, 795, 798`.

## `BallBackend.add_into` (lines 338-344)

**Assumes.**
- The stored ball matrix S encloses T, and X encloses A. *Caller: all calls below.*
- In i and in j no number occurs twice, and all are in range. *Test: lines 340-341 with `guard_indices`. At `cells/cell_form.py:1092` the list carries the three facts of `index_tensor`, and they are tested at once. In the other calls with lists these arrive reshaped to a column and a row, without the facts. Then the test runs on the card and reports; for the report see `BallBackend.product`. The report is read only after the writing. Ranges are not tested. They cannot repeat a number. They occur at `cells/cell_form.py:1092` (all rows) and at `cells/cell_geometry.py:604`, where both lie inside S.*
- The lists are right before the call, since the report comes late. *Caller: in `cells/cell_form.py` S is the square matrix with `n_all` places, or at `:1092` the strip of the mode i with `n_all` columns, and there are four kinds of lists: the places `ix_x[i]` and `ix_rows[i]` of an own mode i; the 2k hold places, `n_x` − `n_cols` onwards (`:1059`), or the first k of them; the port places. Each kind lies inside S and repeats nothing (`_offsets`, conclusions 1 to 4, on the page of `cells/cell_form.py`; `port_matrices` on the page of `cells/columns.py`). The mode i is own at all these calls: `:540` for `:615, 616, 646`; `:1081` for `:1089-1103`; `:1150-1158` for `:1160, 1161`; `:1162` for `:1165, 1166`.*
- X has the shape of the part S[i, j]. No line tests it: a smaller X, for example one row, would be repeated. *Caller: by reading, the shapes agree in all calls below.*
- If S is real, X is real. *Caller: only `cells/cell_geometry.py:604` has a real S. There X is a sum of results of `kron` of real tables.* (With ranges PyTorch would drop an imaginary part.)

**Concludes.** Nothing is returned. The arrays of S are changed: at the places (i_p, j_q) S now encloses t + a_pq. All other places are unchanged. X may be a part of S, because the sums are formed in new arrays first. Otherwise X keeps its values. Where the new radius is finite, the old radius and that of X were finite.
If X has no entry, the sum stops the call as in `BallBackend.evaluate`, and S is unchanged.
If a list repeated a number, S would be wrong in these places. This would be reported, and the matrix thrown away with the call.

**Computes.** Exact object: t + a. The sum as in `BallBackend.evaluate`; then the three new arrays are copied into S.

**Why.** *The sum.* `S.view` gives the part S[i, j] as a ball matrix that encloses T[i, j] (`Ball.view`): row p, column q holds the ball of S at (i_p, j_q). X has the same shape. By `BallBackend.evaluate`, conclusion 1, the sum Q encloses t + a_pq, in three new arrays; S and X are only read. So nothing is overwritten before the sum is finished, also if X is a part of S.
*The writing.* Without a report the numbers i_p are different and lie in S, and so do the j_q (`guard_indices`; for ranges see "Assumes"). So different (p, q) belong to different places of S. Each place gets the three numbers of one ball, and no other place is written (*specification: `Assumptions.md`, section 8, N16*). The type fits: Q is complex if S is; if S is real, X is real and so is Q. All steps run on one stream, in this order.
*Finite radius.* The last step is `ball_add`; by its conclusion 1 a finite new radius means that both old radii are finite. ∎

**In Lean.** `arith.backends.BallBackend.add_into.contract` (`Audit/arith/backends.lean`): into a complex matrix, and into a real one with a real X, without a report and with lists without repeats: the listed places enclose t + a. What is stored is said by the model itself (by reading): at each listed place one `ball_add` of the entry of S and the entry of X, and every other place unchanged. The theorem adds that these balls enclose t + a. That a repeated number gives a report is also part of the definition. That X may be a part of S rests on the model, which takes S and X as separate values (by reading). `BallBackend.add_into.contract_radius`: in the same two cases, a finite new radius at a listed place shows that the old radius and the radius and high words of the entry of X were finite.

**Used by.** `cells/cell_form.py:615, 616, 646, 1089, 1090, 1092, 1096, 1102, 1103, 1160, 1161, 1165, 1166`; `cells/cell_geometry.py:604`.

**Open.**
- **Not in Lean.** That the call stops for an X without an entry is not in Lean; the model has a result there.

## `BallBackend.mid` (lines 346-347)

**Assumes.** Nothing. X is any ball matrix or expression.

**Concludes.** The one output is the array h of the high words. If X is an expression, it is evaluated first. The array is not a copy; nobody writes into it (by reading the calls below).
Nothing is said about l and r. So the number x lies within r + 2u|h| of h only for a reader who also knows that r and h are finite (`Words.md`, section 2). **A test of h alone says nothing about x.**

**Computes.** h.

**Why.** Definition of the output, and |l| ≤ 2u|h|.

**Used by.** `cells/band_closing.py:42, 57, 482`; `cells/block_leaves.py:418`; `cells/cell_form.py:240, 333`; `cells/elimination.py:258, 444, 447, 453`. All but one use h as a proposal:
- a start for a factorisation: `cells/elimination.py:258` (tested at `:298`), `:453` (tested at `:476`); `cells/band_closing.py:42` (tested at `:51`), `:57` (tested at `:493`);
- scales and shares: `cells/elimination.py:444, 447`; `cells/band_closing.py:482` (tested at `:493-496`); `cells/cell_form.py:240` (tested at `:245`);
- a change of variables, for which any matrix is allowed: `cells/cell_form.py:333`;
- **not a proposal:** `cells/block_leaves.py:418`. Lines 417-420 there test that h = 0 in the rows and columns of the hold unknowns, for modes without holds, and then leave these rows and columns out. This shows only |x| ≤ r, not x = 0: the ball (0, 0, 1) passes. So the test supplies nothing. A test of the radii could not replace it, because `cells/elimination.py:519, 526` add 2⁻¹⁰⁰⁰ to each radius. That x = 0 comes from the construction: only `cells/cell_form.py:1089-1103` writes there, for modes with holds, and `cells/elimination.py:415-419` sets the common block to 0. The page of `cells/block_leaves.py` (`CellLeaves.run`, "Dropped hold columns") says so.

**Open.** Nothing.

## Other functions

Proposals: all are methods of `FloatBackend`, with plain doubles. They are used through `FLOATS` (`cells/field_products.py:10`) for four things. A change of variables (`cells/cell_form.py:327`): any matrix is allowed. Weights (`cells/cell_form.py:744-746`): their sum ≤ 19/20 is tested at `:764`. The closing matrix (`cells/band_closing.py:346, 371-373`): tested at `:51, 493`. Sizes only (`cells/cell_form.py:1307`): at `:377` the same geometry is made again with balls. The self-test (`checks/selftest_stage.py`) uses them too.

| function | lines | class | what it does |
|---|---|---|---|
| `to_device` | 18-22 | glue | copies an array to the card; see `index_tensor`, and `Assumptions.md`, section 8, N4 |
| `index_host` | 69-72 | glue | the host copy of an index array, or a new copy; used at `cells/cell_form.py:146` |
| `FloatBackend.table` | 80-86 | proposal | the middles of Arb balls, rounded to doubles |
| `FloatBackend.data` | 88-89 | proposal | array to the card |
| `FloatBackend.num` | 92-98 | part of `FloatBackend.scale` | exact number to double |
| `FloatBackend.scale` | 100-104 | proposal | multiple |
| `FloatBackend.mm` | 106-109 | proposal | product |
| `FloatBackend.hm` | 111-113 | proposal | product with the conjugate transpose |
| `FloatBackend.kron` | 115-116 | proposal | Kronecker product |
| `FloatBackend.zeros` | 118-119 | proposal | zero matrix |
| `FloatBackend.cat` | 121-124 | proposal | join |
| `FloatBackend.view` | 126-127 | proposal | rearrangement |
| `FloatBackend.add_into` | 129-130 | proposal | sum into a matrix |
| `FloatBackend.adjoint` | 132-133 | proposal | conjugate transpose |
| `FloatBackend.accumulate` | 135-146 | proposal | sum of a multiple into a matrix |
| `FloatBackend.slice` | 148-149 | proposal | part of a matrix |
| `FloatBackend.evaluate` | 151-152 | proposal | returns its input |
| `FloatBackend.mid` | 154-155 | proposal | returns its input |
| `BallBackend.__init__` | 172-184 | glue | tests and stores the switches and the number of bits; sets `sharp` on. With `keep_low_parts` it would also change a global switch of `arith/balls.py`; no call gives it |
| `BallBackend.operand` | 244-245 | part of `BallBackend.product_nt` | a pass to `IntegerOperand` (`arith/balls.py:797-816`) |
| `BallBackend.product_nt.split` | 275-276 | part of `BallBackend.product_nt` | a complex row becomes two real rows |
| `BallBackend.product_nt.join` | 283-284 | part of `BallBackend.product_nt` | two real columns become one complex column |
| `BallBackend.short_by_size` | 289-290 | glue | chooses between two products that are both covered |
