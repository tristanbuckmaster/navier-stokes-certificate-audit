# cells/block_zero.py

Block 0 is the part l = 0 of the quadratic form. The fields there are real, so the data of the modes n and −n are complex conjugates. For each cell the file takes the complex matrices of the modes from `cells/cell_form.py`, eliminates the inner unknowns ξ, passes to the unknowns y on the skeleton (sides and corners of the mesh) and adds the modes n and −n to one real matrix in the unknowns Re y, Im y and the data columns. Each step may only lower the form.
The matrices go through `cells/block_leaves.py` to files and from there to the elimination. The list of unknowns goes to the tests in `assembly/index_checks.py`. `congruence_pair` also serves the other blocks.
**Notation.** u, RN, RU, RD, "pair", "encloses" and "small" as in `Audit/Common/Words.md`, sections 1 and 2. This file multiplies balls only in two-pass products (`short_product`; page `arith/balls.md`, there also why the one-pass way is not taken here). For these |l| ≤ 2u|h| is enough, and the page writes this where only this is known. form(S, y) = y\*Sy. A matrix "of the lower triangle" has the given entries at and below the diagonal and their conjugates above it. p = 1+2⁻³⁰ and CR = 4112·2⁻¹⁰¹ = 131,584u² are exact doubles (:25-27).
**Fault word.** Kernels report failures by bits in one word on the card. All kernels of this file run on the current stream, in order. The only second stream of the process (`cells/block_leaves.py:277`) copies finished matrices to the host. So no report made here is lost. The word is read at :423 and :476, and for the other blocks at `cells/block_leaves.py:377`.

Line numbers without a file name belong to `cells/block_zero.py`, unless they directly follow another file name.

**State.** Every section is proved by hand. In Lean (`Audit/cells/block_zero.lean`): `scaled_sum`, `add_real_form` (conclusion 1), `schur_loss`, `subtract_loss`, `congruence_pair` and `RealBlockZero.real_leaf`; each of these sections has a paragraph **Lean**. The proofs of `column_weights_of`, `add_scaled`, `subtract_loss`, `congruence_pair`, `build`, `complex_leaves`, `positions` and `cell` have had a second reader (29 December 2026). Four facts on library functions are taken from `Audit/Common/Assumptions.md`, section 8, with the source of PyTorch 2.9.1: L6 in `congruence_pair`, L11 in `column_weights_of`, N12 in `hermitian`, N24 in `subtract_loss`. The meaning of block 0 as a lower bound rests on `cell_form` and on the theorem in `Audit/Common/CellForm.md`; what is not proved there stands at `RealBlockZero.complex_leaves`, Why.

## `plane_sign` (lines 31-39)

For a datum i on the plane z = 0 the function gives the sign that the datum takes under the reflection z → −z. For a corner (kind 2) the four signs are 1, −1, −1, 1. For a side the function first tests 0 ≤ i < 6q+8 (:38); it gives −1 for q+2 ≤ i < 4q+7 and +1 otherwise. A side on z = 0 has 3(q+2) + 2(q+1) + q = 6q+8 data, and the −1 range is exactly the set of data that the numbering leaves out for n = 0 (`cells/mesh.py:155-157`). For a corner the number i is not tested; the only call gives i = 0, 1, 2, the slots of a corner for n ≠ 0 (`cells/skeleton.py:153-156`; the fourth, ψ, exists only for n = 0, `cells/mesh.py:171-172`). A number above 3 would stop with an error of Python. A negative number would be accepted silently, but none occurs, since i comes from an enumeration.

**The sign has no effect in the program.** The only call is `RealBlockZero.build` (:274). There the sign is used only if the test at :275 holds. For l = 0 this needs j = 0, and the list of plane data contains no datum with j = 0 (`cells/skeleton.py:153`). So nothing downstream may name this function as supplier of a sign. The data with n = 0 that vanish on z = 0 are left out earlier, by the numbering itself (`cells/skeleton_maps.py:73`, `:84`), and this is tested again at `assembly/skeleton.py:266-277` (started by `assembly/index_checks.py:1684`), which demands exactly the right slots for n = 0 at z = 0. The test at `assembly/index_checks.py:428-430` does not show it: its table of signs is 0 outside the plane data (:267-270 there), and these have n ≠ 0, so it only demands that no place is −1. In `plane_sign` itself only the range test at :38 acts.

**Open.** Nothing.

## `half_lattice` (lines 42-46)

Input: integers j, l. Of the two labels (j, l) and (−j, −l) the function returns the one with (l, j) ≥ (0, 0) in lexicographic order, and a third number: +1 if this is the given label, −1 if it is the other one. For l = 0, the only case that matters, the result is (|j|, 0, +1) for j ≥ 0 and (|j|, 0, −1) for j < 0. The label (0, 0) gets +1. There are no assumptions and no rounding. Callers use: each pair of conjugate modes gets one common label, and the sign says whether the mode is the conjugate one. **Used by.** `RealBlockZero.build` (:272, :275), `RealBlockZero.positions` (:436, :439). **Open.** Nothing.

## `column_weights_of` (lines 64-66)

**Assumes.**
- d is a vector of doubles or complex doubles; only the real parts are read. No assumption on their size is needed. *Caller: :455, the diagonal of a complex pair.*
- The library's exponent function `frexp` gives e with 2ᵉ⁻¹ ≤ v < 2ᵉ for a finite v > 0. *Specification: `Audit/Common/Assumptions.md`, section 8, L11; CUDA math API and C11 for `frexp`, source of PyTorch 2.9.1.* Conclusion 1 does not need the left half; conclusion 2 does (w ≤ 2v), and `RealBlockZero.real_leaf` uses that only against losses of very small numbers. For v = +∞ any exponent does no harm: the test at :60 admits only whole numbers for which 2ᵉ is a normal double.

**Concludes.** One output, a vector w; nothing else is changed. If the function returns:
1. Each w_i is a positive finite double and a power of two, so 1/w_i is exact.
2. If Re d_i is finite, put v_i = RN√|Re d_i|. Then w_i = 1, or v_i < w_i ≤ 2v_i.

The values are used only as weights, and any positive weights are allowed there. Conclusion 2 is needed only for very small numbers (see `RealBlockZero.real_leaf`).

**Computes.** v = RN√|Re d|. The exponent e is that of v if v > 2⁻¹⁵⁰, and 0 otherwise (`arith/front.py:100-102`). If v is not a number, the comparison is false and e = 0. The program stops unless all e lie in [−1022, 1023] (:60). Then w = 2ᵉ is put together from its bits, without rounding (:61). An empty d gives an empty w.

**Why.** *1.* Behind the test at :60 each e lies in [−1022, 1023] (the change from 32 to 64 bits is exact; an empty list passes). The bits at :61 have sign 0, exponent field e+1023 between 1 and 2046, and digits 0. So w = 2ᵉ, a normal double. Its inverse 2⁻ᵉ has −1023 ≤ −e ≤ 1022; it is a multiple of 2⁻¹⁰⁷⁴ and so a double.
*2.* Let Re d_i be finite. The root is rounded once, so v_i is finite. If v_i > 2⁻¹⁵⁰, `pow2_exponent` gives 2ᵉ⁻¹ ≤ v_i < 2ᵉ, that is v_i < w_i ≤ 2v_i. Otherwise e = 0 and w_i = 1.
*Not finite.* If Re d_i is not a number, e = 0 and w_i = 1. If it is infinite, v_i = +∞, and the call stops at :60 or w_i is a power of two as in 1. ∎

**Used by.** `RealBlockZero.real_leaf` (:455).

**Open.** Nothing.

## `hermitian` (lines 73-76)

Input: a square matrix t, complex. Output: a new matrix M on the card with M_rs = t_rs for r ≥ s and M_sr = conj(t_rs) for r > s. Each entry is a sum of one number and zeros, so nothing is rounded (finite entries; for complex arrays *specification* N12 of `Audit/Common/Assumptions.md`, section 8). The part of t above the diagonal is not read, except that it is moved to the card. t itself is not changed. If the diagonal of t is real, M is exactly Hermitian. The function does not make the diagonal real; both callers supply this: `congruence_pair` sets the imaginary parts to 0 right after the call (:207-208), and `RealBlockZero.real_leaf` gets its matrices from `congruence_pair`, whose diagonals are real. The function is applied to the high words and to the low words separately, so h+l becomes the Hermitian matrix of the lower triangle of the given pair. **Used by.** `congruence_pair` (:206), `RealBlockZero.real_leaf` (:453). **Open.** Nothing.

## `scaled_sum` (lines 86-104)

This is the kernel on the card; its text stands in a Python string.

**Assumes.** For each place let (o, o') be the old target pair and (x, x') the source pair.
- The scale is s = 1 or s = −1. *Caller: `add_real_form` (:171-172) with f = 1 from :454.* The kernel accepts other scales. No call uses one, and nothing is claimed for them.
- |o'| ≤ 2u|o|. *Caller: `RealBlockZero.real_leaf` starts with zeros (:447), and conclusion 2 below keeps the property from call to call.*
- |x'| ≤ 4u|x|. *Caller: `RealBlockZero.real_leaf` takes the pairs from `congruence_pair`, whose conclusion 3 gives even 2u|x|.*
- All places are inside the arrays, and no target place occurs twice in one call. *Test: `add_scaled` (:139-142), bit 16.* Two different places (row, column) are two different addresses, since the target is a contiguous matrix (:447).
- Additions, products and fused products of the card round to nearest as in IEEE 754, also for very small numbers. *Specification: `Audit/Common/Assumptions.md`, section 1.*

**Concludes.** The outputs are the two target arrays; nothing is returned and no fault bit is set. At each target place named by the lists let (h, l) be the new pair. All other places are unchanged.
1. If x = 0, the pair is unchanged. This is right, because x' = 0 by the third assumption.
2. If x ≠ 0 and h is finite: |h+l − (o+o') − s(x+x')| ≤ 9u²(1+u)(|o|+|x|), and |l| ≤ u|h|. So |l| ≤ 2u|h| in all cases.
3. If the old target is (0, 0), then h+l = s(x+x') exactly.
4. If x, o, x' or o' is infinite or not a number, then h is not finite. The exception is x = 0, where x' is not read.

**Computes.** Thread k with k < n_rows·n_cols treats row ⌊k/n_cols⌋ and column k mod n_cols of the sum. The threads beyond do nothing. The exact object is (o+o') + s(x+x').
- P = RN(sx), and P' = RN(sx' + the rounding error of P). For s = ±1 this is P = sx, P' = sx', without rounding.
- (S, E) = the sum of o and P with its exact error, S+E = o+P.
- E₁ = RN(E + RN(o'+P')).
- (h, l) = the sum of S and E₁ with its exact error, h+l = S+E₁.

**Why.** Only two roundings lose something. The first loses at most u|o'+x'| ≤ u²(2|o|+4|x|). For the second, |E| ≤ u|o+P| ≤ u(|o|+|x|), so it loses at most u²(|o|+|x|) + u²(1+u)(2|o|+4|x|). Together this is at most 9u²(1+u)(|o|+|x|). Sums that are very small are exact, so no extra term is needed. For o = o' = 0 we have S = P, E = 0, E₁ = P', and nothing is lost.

**Used by.** `add_scaled` (:146-150), through the C function in lines 106-115.

**Lean.** `cells.block_zero.scaled_sum.contract`: conclusions 1 to 3; of conclusion 4 that a finite h has a finite o, and for x ≠ 0 finite o', x, x'. It assumes also that the two target arrays have no common address and that no source address is a target address (*`RealBlockZero.real_leaf`: the sources are the arrays of a piece, the target is the new matrix of :447*). The two bounds on the low words are taken where the high word is finite. The kernel is the definition `scaled_sum`: all threads, in any order; the places of the lists are parameters.

**Open.** Nothing.

## `add_scaled` (lines 123-151)

**Assumes.**
- The assumptions of `scaled_sum` on s, on the sizes of the low words and on the arithmetic. *Caller: `add_real_form` (:171), see there.* This function does not test the low words.
- D and X are pairs of matrices of doubles with one layout each. *Test: :128-130.* In each pair the low array has the shape of the high one, and D shares no memory with X. Not tested. *Caller: `add_real_form`: D is made at :447 as two n×n arrays; X is one part of the two arrays made at :453.*
- The lists of places are contiguous 64-bit integers (:131-133), and their lengths agree with the shapes (:134-137). *Test.*
- All places are in range, and the target places are distinct. *Test: :139-142 with `arith/balls.py:1131-1146`. A violation sets bit 16. The word is read at :476.* The kernel is started before the word is read, so a place out of range would first be written, perhaps into another array. This cannot happen here: *caller `add_real_form`* chooses only target places in [0, n) (:160) and source rows that exist (:160, :163, :167). So nothing outside the two matrices of D is written, and a caught failure damages no other array. The test can only find a target place that occurs twice, and then the leaf is not used, because :476 stops the call before it returns.
- rows·columns < 2³⁹ (:138), so the number of blocks of 256 threads fits into 32 bits. *Test.*

**Concludes.** The function returns nothing. It changes only the two arrays of D, at the places (row_to[r], col_to[s]), as in the conclusions of `scaled_sum` with the source (row_from[r], col_from[s]). It may set bit 16 of the fault word. If there are no rows or no columns, nothing is changed (:143-144). If the kernel could not be started, the program stops (:151; *specification: N2 of `Audit/Common/Assumptions.md`, section 8*). A missing list stands for all places in order; the only caller always gives all four lists.

**Computes.** D ← D + s·X on the chosen places. The scale must satisfy 2⁻³⁰⁰ < |s| < 2³⁰⁰ (:127); a value that is not a number fails this test. The certified calls have s = ±1.

**Why.** Let N = rows·columns. For N = 0 the call returns before the kernel (:143-144).
- *Each place once.* Let 1 ≤ N < 2³⁹. The call starts B = ⌊(N+255)/256⌋ blocks of 256 threads. B ≤ 2³¹ fits into 32 bits without sign, and 256·B ≥ N. The thread number k is formed with 64 bits, so each k < N occurs once; the others do nothing. k ↦ (r, s) = (⌊k/columns⌋, k mod columns) meets each pair once.
- *Right places.* Both arrays of a pair have the same strides, so one number names the same entry in both. By the tests at :134-137 the lists have one entry for each r and s. The lists come from the host as new arrays without a summary, so `guard_indices` does not stop the call but sets bit 16 if a place is out of range or a target row or column occurs twice (`arith/balls.md`). If the bit is not set, different pairs (r, s) have different targets. So no two threads touch the same target, and X is only read.
- *The value.* The thread of (r, s) does what `scaled_sum` concludes, with s = ±1. That a call sees the finished result of the call before holds because both run on one stream. The lists and views that Python gives up while the kernel waits are given out again only to later work of this stream (N1 there). ∎

**Used by.** `add_real_form` (:171).

**Open.** Nothing.

## `add_real_form` (lines 154-172)

**Assumes.**
- Y is a complex pair; Re Y and Im Y satisfy |low| ≤ 4u|high| entry by entry. *Caller: `RealBlockZero.real_leaf` (:453-454), from `congruence_pair`, conclusion 3. Reflecting the lower triangle keeps this.*
- pa = (pa₀, pa₁) and pb are lists of places with values −1 or in the range of H, and sa, sb are ±1. They have one entry for each row and column of Y. For each sign and each p the places ≥ 0 are distinct. *Caller: `RealBlockZero.real_leaf` (:452), from `RealBlockZero.positions`, conclusions 1 and 2. The distinctness is also tested in `add_scaled`. The length is not tested against Y; it is right by `RealBlockZero.complex_leaves`, conclusion 2.*
- f = 1. *Caller: :454.*
- a0 = b0 = 0 and a1 = b1 = n, the order of H. *Caller: :454.*

**Concludes.** Nothing is returned. The pair H is changed; bit 16 of the fault word may be set. Let H also denote the exact value h+l, and define for real vectors x, x' the complex vectors
v_r = x(pa₀[r]) + i·sa_r·x(pa₁[r]), v'_r = x'(pb₀[r]) + i·sb_r·x'(pb₁[r]), where a missing place (−1) counts as 0.
1. The exact object that is added is the real matrix G with xᵀGx' = Re Σ conj(v_r)·Y_rr'·v'_r'.
2. The entry (μ, ν) of H receives one summand for each pair ((r, p), (r', p')) with pa_p[r] = μ and pb_p'[r'] = ν. The summand is ±Re Y_rr' or ±Im Y_rr'. Each summand is added by `scaled_sum`, with the error stated there. Entries without a summand are unchanged.
3. If the high words of H are finite, all pairs of H again satisfy |l| ≤ 2u|h|.

Rows with two missing places have no effect. An empty selection is passed over (:164, :168).

**Computes.** With s = sa_r, s' = sb_r' the summands are
- p = p' = 0: Re Y;
- p = p' = 1: s·s'·Re Y;
- p = 0, p' = 1: −s'·Im Y;
- p = 1, p' = 0: s·Im Y.

The work is split by p, p', s and s', in at most 16 calls of `add_scaled`. Within one call the sign is fixed and the target places are distinct.

**Why.** Expand conj(a + i·s·b)·Y·(a' + i·s'·b') for real a, b, a', b' and take the real part: aa'Re Y − s'ab'Im Y + s·ba'Im Y + ss'bb'Re Y. The rest is `scaled_sum` for each summand.

**Used by.** `RealBlockZero.real_leaf` (:454).

**Lean.** `cells.block_zero.add_real_form.contract`: the identity of conclusion 1 for the exact summands of the definition `add_real_form`. In this definition each entry gets its summands by `scaled_sum`, in the order of the loops of :162-169. That the calls of `add_scaled` do exactly this is not in Lean; it is shown by hand only (Computes). Conclusions 2 and 3 are not stated as theorems.

**Open.** Nothing.

## `schur_loss` (lines 175-184)

**Assumes.**
- wa and wb are vectors of positive finite powers of two, as long as X has rows and columns. *Caller: `RealBlockZero.real_leaf` (:455-458), from `column_weights_of`, conclusion 1. For the data columns the weight is raised to at least 2⁻⁸ (:457), again a power of two.*
- cr is a double ≥ 0. *Caller: :458 with CR.*
- X is a pair of complex matrices with rows of unit stride. *Test: `arith/front.py:41`.*
- `abs_sums` gives upper bounds of the weighted sums of absolute values, and hands on infinity and "not a number". *Contract of `abs_sums` (`arith/front.py:34-46`, kernel `arith/kernels/front_kernels.cuh:439-497`): all its additions and products round upwards.*

**Concludes.** Two outputs a (one number for each row) and b (one for each column); X, wa, wb are not changed. Put m_rs = |Re h| + |Im h| + |Re l| + |Im l| at the place (r, s), and
A_r = cr·wa_r·Σ_s m_rs/wb_s, B_s = cr·wb_s·Σ_r m_rs/wa_r.
1. If a_r is finite, then a_r ≥ A_r − (wa_r+1)·2⁻¹⁰⁷⁴. If b_s is finite, then b_s ≥ B_s − (wb_s+1)·2⁻¹⁰⁷⁴.
2. If all a_r are finite, all entries of X are finite.
3. For every matrix E with |E_rs| ≤ cr·m_rs and all vectors x, y: 2|x\*Ey| ≤ Σ A_r|x_r|² + Σ B_s|y_s|².

If X is empty, a and b are 0. The branch for a third array (radii, :181-182) is not taken: the only call gives a pair.

**Computes.** R_r = RU Σ_s m_rs/wb_s and C_s = RU Σ_r m_rs/wa_r; the quotients by powers of two are taken as products with the exact numbers 1/w. Then a_r = RN(RN(wa_r·RN(R_r·cr))·p) and b_s in the same way. The order of the sums does not matter, since each addition rounds upwards.

**Why.** For 3: cr·m_rs|x_r||y_s| ≤ ½cr·m_rs((wa_r/wb_s)|x_r|² + (wb_s/wa_r)|y_s|²), and sum over r and s. For 1: the rounding of R_r·cr loses at most the factor 1−u or 2⁻¹⁰⁷⁵, the product with the power of two is exact or loses at most 2⁻¹⁰⁷⁵, and the factor p pays for the factors 1−u.

**Used by.** `RealBlockZero.real_leaf` (:458).

**Lean.** `cells.block_zero.schur_loss.contract`: conclusions 1, 2 and 3, for cr finite and ≥ 0. What this section uses of `abs_sums` is a named hypothesis (`AbsSumsUp`: with weights ≥ 0, a finite row or column sum is an upper bound, and the weights that it sums are finite, for a row sum also the entries). *Supplier: `fk_abs_sums.contract` in `arith/kernels/front_kernels.lean`. No lemma derives the hypothesis from it: the step through the wrapper `front.abs_sums` is read only, and how the arrays lie in memory is glue, N27.*

**Open.** Nothing.

## `subtract_loss` (lines 187-194)

**Assumes.**
- All numbers lam_r are finite and ≥ 0. *Test: :190. A number that is not a number fails it, and so does +∞. A pass on an empty list is right.*
- positions is a list of integer vectors as long as lam, with entries −1 or places. Entries outside [a0, a1) are ignored (:192). *Caller: `RealBlockZero.real_leaf` (:461) with a0 = 0, a1 = n and the places from `RealBlockZero.positions`.*
- Each place is met at most 2²⁰ times. *Caller: here at most twice for each piece, by `RealBlockZero.positions`, conclusion 3.*
- Where the old high word on the diagonal is finite, the old low word has |l| ≤ 2u|h|. *Caller: `RealBlockZero.real_leaf`: conclusion 3 of `add_real_form` before the first call, the conclusion below before the next one.*
- `index_add_` on the card adds each number to its place, with additions rounded to nearest in some order, and loses none if a place occurs more than once in a call. *Specification: `Audit/Common/Assumptions.md`, section 8, N24; documents and source of PyTorch 2.9.1.* The leaves run with deterministic algorithms switched on (`cells/block_leaves.py:718`); both ways of the source, with and without them, fit. A place occurs twice in one call for the rows j and −j of a coupled cell.
- `add_to_diagonal` rounds down. *Contract of `add_to_diagonal` (`arith/front.py:49-55`, kernel `arith/kernels/front_kernels.cuh:524-538`).*

**Concludes.** Nothing is returned. Only the diagonal of the pair H is changed. Let v_μ be the exact sum of lam_r over all pairs (p, r) with positions[p][r] − a0 = μ. If the new high word at μ is finite, then
new (h+l) ≤ old (h+l) − max(v_μ, 2⁻⁶⁰⁰), and |l| ≤ u|h|.
So a place without a loss is lowered too, by 2⁻⁶⁰⁰. This is allowed, because lowering is always safe, and it pays for losses below the normal range.

**Computes.** v'_μ = the sum with rounding to nearest, in an order that the library chooses. Then v''_μ = max(RN(v'_μ·p), 2⁻⁶⁰⁰). As all lam_r are finite and ≥ 0, v'_μ is a number ≥ 0 or +∞. So what `clamp` does with "not a number" (L6 of `Audit/Common/Assumptions.md`) does not matter here. Then h − v'' is formed with its exact error e, l₁ = RD(l+e), and the new pair is the sum of RN(h−v'') and l₁ with its exact error.

**Why.** *The sum.* Let N ≤ 2²⁰ be the number of terms at the place μ. The entry starts with 0, and `index_add_` adds each term once, also if a place occurs twice in one call (Assumes). So v'_μ comes from at most N rounded additions of numbers ≥ 0, in some order. An addition loses at most the factor 1−u, also near 0 (an exact sum below 2⁻¹⁰²² is a double). Hence v'_μ ≥ (1−u)ᴺ v_μ ≥ (1−2⁻³³)v_μ, or v'_μ = +∞.
*The factor.* Let v'_μ be finite. If v'_μ·p ≥ 2⁻¹⁰²², then RN(v'_μ·p) ≥ (1−u)(1+2⁻³⁰)(1−2⁻³³)v_μ ≥ v_μ, since 2⁻³⁰ − 2⁻³³ − 2⁻⁶³ − 2u > 0. If v'_μ·p < 2⁻¹⁰²², then v_μ < 2⁻¹⁰²¹ < 2⁻⁶⁰⁰. In both cases v''_μ ≥ max(v_μ, 2⁻⁶⁰⁰). An overflow gives v''_μ = +∞.
*The subtraction.* Let the new high word be finite. By `add_to_diagonal` (sign −1) the old words and v''_μ are then finite, since |l| ≤ 2u|h| < 2¹⁰⁰⁰, and the new low word is finite too. The same contract gives new (h+l) ≤ old (h+l) − v''_μ and |l| ≤ u|h|. ∎

**Used by.** `RealBlockZero.real_leaf` (:461).

**Lean.** `cells.block_zero.subtract_loss.contract`: the conclusions above. `index_add_` adds one term after the other in any order (N24 also allows a tree for 32 or more equal places); the step of `add_to_diagonal` is the text of one thread of `diag_add_kernel` (`diagPair_thread`).

**Open.** Nothing.

## `congruence_pair` (lines 202-243)

**Assumes.**
- (h, l) is a square complex pair. Only its lower triangle is read. S denotes the Hermitian matrix of the lower triangle of h+l, with the imaginary parts of the diagonal replaced by 0. *Callers: `RealBlockZero.complex_leaves` (:419) and `cells/block_leaves.py:376`. Both hand on the lower right part of the matrix that `eliminate_front` leaves. It is a contract of `eliminate_front` that its result is the form of the lower triangle, with a real diagonal.*
- |l| ≤ 2u|h| for the real and for the imaginary part of each entry in the lower triangle. *Same callers; contract of `eliminate_front` (page `arith/front.md`), if no pivot was raised (tested at :417 and `cells/block_leaves.py:375`).* `ball_of_pair` needs this bound. In the ball branch low words are set to 0 where |h| < 2⁻⁹⁶⁹ (`arith/balls.py:1190`). For every factor of a `short_product`, `arith/balls.py:1010-1020` sets bit 32 if l ≠ 0 and |l| ≤ 2u|h| is false, so also if l is not a number. If h is not a number and l = 0, it reports nothing. Entries that are only picked are not tested.
- Where |h| ≥ 2⁻⁹⁶⁹, even |l| ≤ u|h|, for the real and for the imaginary part of each entry in the lower triangle. *Same callers; contract of `eliminate_front` (page `arith/front.md`).* The branch with balls needs this: without it the ball of `ball_of_pair` does not enclose S (page `arith/balls.md`, `ball_of_pair`).
- All words are finite, and the high words are below 10³⁰⁰. *Same callers, the same contract: all words of the lower triangle are finite, and the high words are below 10³⁰⁰.*
- T = diag(T₁, …, T_k) with exact **real** matrices T_i. Where a ball map B_i is given, its numbers are finite, |l| ≤ 2u|h|, and T_i is at most the radius away from h+l; the array handed over as `Ts[i]` is then only its high part and is not used, except for its shape. Without a ball map the array is T_i. *Callers: the maps come from `skeleton_maps` through `block_numbering` (`cells/skeleton.py:175`), with the conclusions 3 to 5 of `GaugedNumbering._cell_map` (`cells/skeleton_maps.py:95-164`; for python-flint see L3 of `Audit/Common/Assumptions.md`). For the data columns T_i is the identity (:411, `cells/block_leaves.py:370`).* The second product uses the transpose of T, not the adjoint, so a complex T would give a wrong result.
- A map without a ball map is a selection: entries 0 and 1, one 1 in each column. *Test: :213 with :197-199. A number that is not a number fails it.*
- The numbers of rows of the T_i add up to the order of S. *Test: :211.*
- The order of the rows of T_i is the order of the unknowns in S. *Callers: `RealBlockZero.complex_leaves`, see there; `cells/block_leaves.py:376` in the same way.*
- Each T_i with a ball map has fewer than 2²⁰ rows (for the short products). *Test: `arith/balls.py:1082`.*
- In the branch with balls: `clamp` hands on "not a number" (`arith/front.py:477`, in `form_below_ball`). *Specification: `Audit/Common/Assumptions.md`, section 8, L6; source of PyTorch 2.9.1.*

**Concludes.** The output is a new pair (H', L') of order N = the number of columns of T. The input arrays are not changed. Bit 32 of the fault word may be set. If the function returns and no fault is reported:
1. If the words on the diagonal are finite, then for all complex y: form(M, y) ≤ form(S, Ty), where M is the Hermitian matrix of the **lower triangle** of H'+L'. In the branch without balls all words are finite, and there is equality.
2. The diagonal of H' and L' is real.
3. In the lower triangle |L'| ≤ 2u|H'| for real and imaginary parts, in both branches; on the diagonal of the branch with balls only where H' is finite, and there even |L'| ≤ u|H'|. The reader of the small stored matrices demands about |L'| ≤ u|H'| and stops otherwise (`elimination/kernels/factor.cu:359`).
4. In the branch with balls the part above the diagonal blocks is 0 and has no meaning. So a reader must take the lower triangle. All do: :453, and for the other blocks `cells/block_leaves.py:816-818`, which stores only the lower triangle.
5. Off the diagonal the entries of the lower triangle are finite and below 2¹⁰²⁰. On the diagonal the subtraction could in principle overflow; this is not tested here. For block 0 the test at :190 finds it, for the other blocks the reader of the stored matrix refuses it (`elimination/kernels/factor.cu:358-360`, `:130`, and `arith/kernels/front_kernels.cuh:622`).

Options: `bits` (default 104) has **no effect**; it goes into an object that is used only to make arrays of zeros. `n_cols` changes only weights, and any positive weights are allowed.

**Computes.** The exact object is T\*ST = TᵀST.
- *No ball map* (:214-216): rows and columns of h and l are picked. No rounding.
- *At least one ball map*: S becomes a ball matrix with radius 2⁻¹⁰⁰⁰ (:223). Y = TᵀS is formed block by block (:224-230), by picking rows or by `short_product`. Then for each block column i the part of Z = YT at and below the diagonal block is formed as the transpose of T_iᵀYᵀ (:234-240). So Z encloses TᵀST in all blocks at and below the diagonal.
- `form_below_ball` (:243, `arith/front.py:455-480`) lowers the diagonal: with weights w_i (powers of two) it subtracts at least w_i·Σ_j rad_ij/w_j over the Hermitian matrix of the radii, and at least 2⁻⁶⁰⁰. It stops if one of these sums is not finite (`arith/front.py:478`).

**Why.** T is real, so T\*ST = TᵀST =: Z°, and Z° is Hermitian. By `hermitian` and :207-208 the two arrays after :208 have the exact sum S; all their words are finite, |l| ≤ 2u|h| in each part, and the high words are below 10³⁰⁰, now in the whole matrix. The rows of T_i are the rows r_i, …, r_{i+1}−1 of S, its columns the columns c_i, …, c_{i+1}−1 of T; by the test :211 the rows fill S.

*No ball map.* By the test :213 column a of T_i has exactly one 1, and `argmax` finds its row. Let o(a) be the number of this row in S. Then (Ty)_r = Σ_{o(a)=r} y_a, so form(S, Ty) = Σ_{a,b} ȳ_a S_{o(a)o(b)} y_b. The result has the words of S_{o(a)o(b)} at (a, b). This gives 1 with equality, 2 (diagonal entries go to the diagonal), 3, and 5, since each part is below 10³⁰⁰ < 2⁹⁹⁷.

*With ball maps.*
- *S as a ball.* By `ball_of_pair` the ball encloses S with radius 2⁻¹⁰⁰⁰ (here |l| ≤ u|h| where |h| ≥ 2⁻⁹⁶⁹ is used), its high words are those of S, and |l| ≤ 2u|h|.
- *First product.* For the block i the rows c_i, …, c_{i+1}−1 of Y° = TᵀS are T_iᵀ·(rows of S that belong to i). If T_i is a selection, they are picked rows. Otherwise `short_product` with "adjoint" gives them, because the adjoint of the real T_i is T_iᵀ. The blocks fill all rows of Y. So Y encloses Y° where its radius is finite.
- *Second product.* Let R be the part of Y° with the rows ≥ c_i and the columns that belong to block i of S. The part of Z° with the rows ≥ c_i and the columns of block i is R·T_i = (T_iᵀRᵀ)ᵀ. That is what :234-240 forms, by picking or by `short_product`; the transpose is taken without conjugation. An entry (r, s) with r ≥ s and s in block i has r ≥ c_i. So every entry of the lower triangle of Z is made, and it encloses Z°. The other entries stay 0 or lie above the diagonal inside a diagonal block; nobody reads them.
- *Contracts.* Both products are two-pass products: S has fewer than 2,000,000 columns (*memory*, `arith/balls.md`, `short_product`). The number of inner terms is the number of rows of T_i. The inner lengths agree by :220 and are tested again at `arith/balls.py:1082`. Bit 32 is not set, so all low words were as required.
- *Finite entries.* `form_below_ball` returned, so all radii in the lower triangle are finite (its test and L6). An entry that comes from a second `short_product` then has finite words and parts below 2¹⁰¹⁹, with |l| ≤ u|h| (`tile_product`, conclusion 3, page `arith/kernels/short_products.md`; it holds for two-pass products, and both products are of this kind). An entry that was only picked in the second step is an entry of Y; it comes from the first `short_product`, with the same conclusion, or it is an entry of S. So its modulus is at most √2(1+2u)·2¹⁰¹⁹ < 2¹⁰²⁰, and |l| ≤ 2u|h| in each part.
- *Lowering.* `form_below_ball` leaves the words off the diagonal as they are. This gives 3 and 5 there. It makes the diagonal real, which is 2. If the diagonal words are finite, it gives M ≤ Z°, that is form(M, y) ≤ ȳᵀZ°y = form(S, Ty), which is 1. Before the last subtraction |l| ≤ 2u·2¹⁰¹⁹ < 2¹⁰⁰⁰ on the diagonal, so by `add_to_diagonal` a finite high word comes with a finite low word and |L'| ≤ u|H'|. This is the rest of 3.
- *The rest.* 4 holds because Z starts with zeros and is written only in the rows ≥ c_i of the columns of block i. The input arrays are not changed, since `hermitian` makes new ones. ∎

**Used by.** `RealBlockZero.complex_leaves` (:419), `cells/block_leaves.py:376` (the coupled cells of the other blocks). Conclusion 3 is also used by `_pack_form`, conclusion 7 (`elimination/stored_forms.md`), for the leaves that are packed at `elimination/block.py:343`. There a word that is not finite is refused (`elimination/kernels/factor.cu:130`). So conclusion 3 must not be weakened further.

**Lean.** `cells.block_zero.congruence_pair.contract`: conclusions 1, 2, 3 and 5, and of conclusion 4 that the entries above the diagonal blocks are the ball 0. Named hypotheses: `short_product` with "adjoint" on the two-pass way, K < 2²⁰ and at most 2,000,000 columns (`AdjointProduct`: without a fault it encloses, and an entry with a finite radius has finite words, |l| ≤ u|h| and parts of h below 2¹⁰¹⁹; pages `arith/balls.md` and `arith/kernels/short_products.md`); the facts on the card library of the old proofs (`OutsideFactsV5`); `clamp` (L6); the two halves of `frexp` (L11). It asks that S and the result have at most 2,000,000 rows (*memory*, as in Why, "Contracts"), so that both products take the two-pass way. `column_weights` may give any weights. What it assumes of (h, l) is what `front.eliminate_front.contract` (`Audit/arith/front.lean`) concludes for the lower triangle of the remaining block; the two are not joined in Lean. The example with all hypotheses uses a selection: no compiled run goes through the branch with balls.

**Open.** Nothing.

## `RealBlockZero.build` (lines 258-380)

No rounding; only integers. Because the real form rests on this list, it is written like a contract.

**Assumes.**
- `block_numbering`(S, 0) gives for each active cell and each n the numbers g of its skeleton unknowns, all ≥ 0, in the order of the rows of the maps, and the numbers for n and −n stand in the same order. *Contract of `block_numbering` (`cells/skeleton.py:160-196`) and `skeleton_maps` (`cells/skeleton_maps.py:229-238` uses the same places for both signs).*
- The data columns of a cell, read without their matrices, are the same as those read with them later. *`column_data` uses one function for both ways (`cells/columns.py:218-251`, `:53-120`) and the same file and the same list of names (`data/read.py:1040-1052`, `:1054-1078`).*
- Data of a cell with holds (the forces of the cell) lie in |n| ≤ J, l ≥ 0, contain with (n, 0) also (−n, 0), and have the same number of forces in all cells. *Test: :303-305.*
- A port is marked "real" in all cells or in none. Only the sentence after conclusion 7 needs this. *The mark: `joined_columns`, conclusion 3 (`cells/columns.md`): the port is global by its name, or it has a field in block 0. Later test `assembly/index_checks.py:349-354`: a port that is not global has no fields both in block 0 and in another block, over all cells.*

**Concludes.** The outputs become the fields `layout`, `leaves`, `maps`, `meta` of the object (:256).
1. *Real unknowns.* The number 2g is Re of the skeleton unknown g, and 2g+1 is Im. After the 2·count skeleton numbers follow the data columns: kappa, zeta (one for each force), Re eta, Im eta (one for each port, in the sorted order of the ports).
2. *Leaves.* The active cells are those with last block ≥ 0. A cell is called coupled if the field couples its modes n with each other. A coupled cell has one leaf with key (0,). An uncoupled cell has one leaf (0, j) for each j = 0, …, J. For j = 0 only the real parts are unknowns.
3. *Places in a leaf.* First the real parts for j = 0, …, J (or the one j), then the imaginary parts, then the data columns. The places fill 0, …, n−1 without gap or repetition. No skeleton place is −1, since the set of dropped data is empty (see `plane_sign`).
4. *Data columns of a leaf.* First all kappa and zeta, if the cell has force data for a mode of this leaf; then Re eta for each port of the cell, in the order of the cell; then Im eta for those ports that are not real. This is the order in which `cell_form` puts them (`cells/cell_form.py:1059`, `:1380`, with `cells/columns.py:301-324`).
5. `csg` is +1 for kappa and −1 for the other data columns.
6. `maps` are the maps T of `block_numbering`, as numbers and as balls.
7. `meta` holds the kept unknowns (both parts of each plane datum with n > 0, and the used data columns), the groups of data columns, the list of ports, the plane data, the signed number of leaves for each data column, and a table that is 1 everywhere.

Each data column occurs in at least one leaf, except Im eta of a real port. *Test: :369.* For a cell without data and for a run without data columns the lists are empty and all steps still work.

**Tested again later.** `assembly/index_checks.py` compares the stored list with tables that the program makes anew from `block_numbering` (`count/assembly.py:131-135`) and from the data. So an error in `block_numbering` itself would not show there. The tests, by lines of `assembly/index_checks.py`, are :360-381 (head, plane data), :383-413 (each mode in exactly one leaf), :415-432 (skeleton numbers; no place is −1), :434-461 (places fill the leaf), :463-488 (cuts), :531-567 (ties), :569-579 (kept unknowns), :581-607, :609-671 (data columns, signs, counts). `count/assembly.py:143-144` and `count/count.py:62` demand that all of them pass. The field `pieces` of the layout is not covered: the test at `assembly/index_checks.py:490-529` looks only at leaves with key 'C', and block 0 has none. No reader of this field was found in block 0. The maps are compared with those of the range of blocks at `cells/block_leaves.py:551-555` (the numbers, not the balls; both come from the same function).

**Computes.** As described in the conclusions 1 to 7.

**Why.** Let N = D.count. Whole numbers of 64 bits; all are below 2N plus the number of data columns, and lists of this length lie in memory.
- *1.* (g, p) ↦ 2g+p maps the pairs with 0 ≤ g < N and p = 0, 1 one to one onto 0, …, 2N−1. The data columns get the next numbers, k for kappa, k for zeta, one for each port in the sorted list, and again one for each port (:287-295). A port has one place in the sorted list, since that is made from a set.
- *The set of dropped data is empty.* It could get a number only at :276, for a plane datum of a mode j that passes :272, so j ≥ 0. As plane data have j ≠ 0 (`plane_list`), j > 0. Then `half_lattice`(−j, −j) begins with (j, j) ≠ (j, 0), so the test :275 is false. So both parts of each plane datum with j > 0 enter the kept list (:278), and no number is replaced by −1 at :330.
- *2.* The table X has the keys (j, 0) for j = 0, …, J and (j, 1) for j = 1, …, J. A coupled cell gets the key (0,), any other cell the keys (0, 0), …, (0, J). The field of the mode 0 is real, so Im y₀ is no unknown.
- *3.* The loops go through p = 0, then p = 1, and for each p through the j of the leaf, upwards. Each list X[(j, p)] is put behind the unknowns collected so far, and its places are the consecutive numbers from there. The data columns come last. So the places of the lists are neighbouring intervals that fill 0, …, n−1. The unknown at the place of slot t of (j, p) is X[(j, p)][t] = 2g+p, g the number of slot t.
- *4.* *Which columns.* By the test :303-305 all stored modes (n, 0) have |n| ≤ J, and with (n, 0) also (−n, 0) is stored. A coupled leaf takes kappa and zeta if some mode (n, 0) is stored, the leaf (0, j) if (j, 0) is stored. The form of the modes js has 2k hold columns exactly if some part of the holds has a mode (n, 0) with n in js (`CellBlock.hold_columns`; line 98 of `cells/leaf_data.py` drops the holds only if no mode (n, 0) is stored at all). For js = all modes and for js = (j) or (−j) this is the same condition. *Which order.* In the form the hold columns stand first, kappa before zeta (`cells/cell_form.py:1059`, :1078-1079, :1102), then the port columns (:1380). These are η or Re η for all ports in the order of `column_data`, then Im η for the complex ports in the same order (`port_matrices`, `real` = 1). Lines 313-318 write the same list, with the ports of `column_data`; the ports and their order are the same with and without matrices.
- *5.* The kappa have the numbers from g0 to g0+k−1, and all other data columns larger ones.
- *6 and 7* are read off from :365-380 and `block_numbering`. The kept list has the plane data with n > 0 from :278 and the used data columns from :374; the plane data with n < 0 are the conjugates and are passed over at :272.
- *The test :369.* Let P be the number of ports, a the number of those that are complex in some cell, b of those that are real in some cell. Each port of the list belongs to an active cell, and each leaf of this cell has its first column; its second column occurs exactly if it is complex in some cell. Kappa and zeta occur all or not at all. So the number of used columns is (2k or 0) + P + a, and the test demands 2k + 2P − b. If each port is always real or always complex, a + b = P, so the test says that kappa and zeta occur. Then every data column occurs, except Im η of the real ports. ∎

**Used by.** `RealBlockZero.__init__` (:256). The fields are read by `RealBlockZero.positions`, `RealBlockZero.real_leaf`, `RealBlockZero.cell`, `RealBlockZero.complex_leaves` and `cells/block_leaves.py:573-585`. The worker processes get them from the parent process (`cells/block_leaves.py:732-735`).

**Open.** Nothing.

## `RealBlockZero.complex_leaves` (lines 382-426)

**Assumes.**
- `cell_form` returns a pair. If its diagonal is finite, its form (lower triangle) is at most F_js(ξ, x, d), for all values of the inner unknowns ξ, the traces x and the data columns d, in this order. Here F_js = sup over the multipliers of the infimum over the other inner unknowns (called y there) of the formula 𝓔₀ with ten terms, `Audit/Common/CellForm.md`, section 4, for block 0 and the own modes js. *Contract of `cell_form`, conclusion 1, called at :402-404 (the order: `cells/cell_form.py:1361-1373`). What it takes for granted stands there.* If the diagonal is not finite, `eliminate_front` (:416) refuses the pair (`arith/front.py:386, 406`). Between :402 and :416 only `column_weights` (:414) reads the numbers of the pair, for a scale. Its inputs are the fields, the modes and the budgets of `CellBlock` (:391-401); the options switch on real data columns (:391, :394).
- The matrices are new, since they are overwritten (:416), and they stand in no store. *`cells/cell_form.py:1523-1525`: a new object for each call. The pair lies in the memory of the matrix F of this object, which the object has given away (page `cells/elimination.md`, `eliminate_y` and `FormTail._finish_form`).*
- `eliminate_front` with no further additions announced (:416) returns a pair (h, l) whose lower right part S satisfies: form(S, z) ≤ form(M, (ξ, z)) for all ξ and z, if no pivot was raised. *Contract of `eliminate_front` (`arith/front.py:258-418`).*
- No pivot was raised. *Test: :417. If it fails, the call returns nothing.*
- The maps T_|j| are the maps of `build` for this cell, and T is the same for j and −j. *:408-409, from `RealBlockZero.build`, conclusion 6.*
- The rows of T_|j| stand in the order of the traces x of `cell_form`. *Contracts of two exact functions: `skeleton_layout` (`cells/cell_geometry.py:129-140`) and `GaugedNumbering._cell_map` (`cells/skeleton_maps.py:104-129`). Both pages state the same order: the left, right, lower and upper side, then the four corners (lower ones first, inner radius first); within a side three velocity components, two derivatives, the pressure. The program itself compares only the number of rows (:211).*
- For conclusions 6 and 7: the contracts of `_prepare_modes`, `_load_snapshot`, `equality_keys_of_matrices` (`cells/cell_form.md`), `Closings.closing_inverse` (`cells/band_closing.md`) and `CellBlock.free_data_table` (`cells/leaf_data.md`).
- The store `products` holds only results for this cell. *Caller: `cells/block_leaves.py:278`, `:301`: a new store for each cell.* The store `S.lowering_memo` keeps only numbers of this cell (`cells/leaf_data.py:259-261`).

**Concludes.** The outputs are a list and a record, returned. If the call returns:
1. For a coupled cell the list has one item with js = (−J, …, J). For an uncoupled cell it has one item for each j = −J, …, J, in this order.
2. An item is ((h, l), K). K names the parts of the unknowns: (j, 'x', number of columns of T_|j|) for each j in js, then (0, 'c', number of data columns) if there are any.
3. Let y_j be the skeleton unknowns of mode j and d the data columns. T_|j| is the exact map, not its rounded array. If the diagonal words of h+l are finite, then for all complex y, d the form of the lower triangle of h+l at (y, d) is at most F_js(ξ, (T_|j|y_j)_j, d), for every ξ. So it is at most the infimum over ξ. *Comparison with the exact form:* the theorem in `Audit/Common/CellForm.md`, section 5, says that the formulas 𝓔_l of all blocks **together** lie below the exact form J_K of the cell, up to the terms of the labels that are left out and a multiple of |κ|². For block 0 alone nothing is claimed. In an uncoupled cell 𝓔₀ is the sum of the formulas for the single j (section 8, item 4 there), so all items together take the place of 𝓔₀.
4. The diagonal is real. In the lower triangle |l| ≤ 2u|h| in each part, on the diagonal where h is finite. Off the diagonal the entries are finite and below 2¹⁰²⁰.
5. The bits of all kernels up to here were 0 when the word was read (:423).

6. *The record belongs to these matrices.* It holds the degree Q, the data key of the cell, the *book* (the table of the numbers used), and the closing matrices and matrices K₀ as keys of 64 bits. It is compared in the tests of the index and not used for the matrices. `check_summaries_complete` (`assembly/index_checks.py`) needs the following as its assumption (B) for block 0.
   - (a) *Book.* The numbers in it are those in the matrices, in the sense of the contract of `free_data_table` (`cells/leaf_data.md`). The weights w_α are those of the finished forms. The tables of port coefficients and port sources are empty, because no port acts on a band mode (*data check `checks/mode_rule.py:65`*).
   - (b) *Keys.* For each closing matrix that the forms used, the record has the key of this matrix, or of its conjugate, under its label. For each matrix K₀ of an own mode, or of another mode with a port matrix, it has the key of K₀ or of its conjugate; without shifts it has none, and there is no other block then. The label says which of the two. If two rows of block 0 share the label of a closing matrix, only the later key is kept. Both rows use one matrix, bit for bit (`Closings.closing_inverse`, conclusion 5, `cells/band_closing.md`), so this key speaks for both.
   - (c) *Degree and data key* are those of `block`, from which the forms were made.
7. *Order of the weights.* Each call of `cell_form` adds exactly two tables at the end of one list, first w_s, then w_v (page `cells/cell_form.md`, `_load_snapshot`; in block 0 there is always a store of products, so the form is made as part B and `_xk_diagonal` adds none). A coupled cell makes one call. An uncoupled cell makes one call for each j = −J, …, J, so its list is w_s, w_v, w_s, w_v, …, two tables for each j in this order.

The call also changes the stores `products` and `S.lowering_memo`.

For an uncoupled cell the program also demands at most 20,000 unknowns (:405). **Conclusion 3 needs this** if the cell has ports. After a form with ports, several modes and more than 20,000 unknowns, `cell_form` empties the tables of the ports that it was given (`cells/elimination.py:565-567`). They are made once for all j (:394), so the next j would be formed without its port data. The test counts the same unknowns and stops before the next j. A coupled cell makes only one form.

**Computes.** M = the pair of `cell_form`. n_c = the number of data columns, n_ξ = the number of inner unknowns. For the data columns the scaling uses weights max(√|M_ii|, 2⁻⁸) (:414); weights only choose the scaling by powers of two. Then S = the pair after the elimination of ξ, and the result is `congruence_pair`(S, T) with T = diag(T_|j| for j in js, identity of order n_c). A leaf without inner unknowns would stop in `eliminate_front`: the kernel at `arith/front.py:294` cannot be started on an empty matrix, and at the latest the maximum of an empty array fails at `arith/front.py:394` (page `arith/front.md`). So nothing wrong could come out.

**Failure.** `cells/block_leaves.py:304-306` catches the two kinds of errors listed at `cells/block_leaves.py:36`. It clears the word and the stores of this cell and records the cell as failed. The matrices are lost with the call. `S.lowering_memo` stays; it holds numbers that were computed without the card. `count/leaf_stage.py:84-89` stops the stage if one cell failed.

**Why.** Fix one js. Write M for the Hermitian matrix of the pair of `cell_form`, S for that of the lower right part after `eliminate_front`, z = (x, d).
- *1.* The loop at :397 has one turn for a coupled cell and one for each j otherwise; each turn adds one item at :422.
- *2.* The sizes are those of the maps. By the test :211 in `congruence_pair` the numbers of rows of the maps and n_c fill the order of S. The number of columns after the x-parts is n_c, since the last map is the identity of order n_c.
- *3, the form.* The data columns n_c and the inner unknowns n_ξ are read from the table of offsets: `n_x` minus the end of the x-part, and the end of the ξ-part. So the order of M is (ξ, x_j for j in js, d). *Own modes in the order of js:* the list of modes has block 0 first (`cells/leaf_data.py:93`), with n in the order of js, and `_offsets` keeps the order of the list. `cell_form`, conclusion 1, gives form(M, (ξ, z)) ≤ F_js(ξ, z). A diagonal word of M that is not finite would make this empty, but then `eliminate_front` does not return with `n_raised` = 0 (page `arith/front.md`, `eliminate_front`, first conclusion).
- *3, the ports.* `cell_form` empties the port tables only if a form has more than 20,000 unknowns, ports and more than one mode. In an uncoupled cell the test :405 then stops the call at once. So each later form had its port tables complete. A coupled cell has one form.
- *3, the elimination.* At least one ξ exists, as `eliminate_front` returned. It returned with no raised pivot (:417). So form(S, z) ≤ form(M, (ξ, z)) for all ξ, z; the lower triangle of S has finite words, high words below 10³⁰⁰, |l| ≤ 2u|h|, and a real diagonal. The weights at :414 are free.
- *3, the traces.* The maps at :408-409 are the maps of this cell for |j|, with their balls; the identity is a selection. The rows of T_|j| stand in the order of x_j (Assumes), and the parts stand in the order of js, then d. So all assumptions of `congruence_pair` hold. With its conclusion 1, if the diagonal words of the result are finite, form(h+l, (y, d)) ≤ form(S, ((T_|j|y_j)_j, d)) ≤ form(M, (ξ, (T_|j|y_j)_j, d)) ≤ F_js(ξ, (T_|j|y_j)_j, d).
- *4* is `congruence_pair`, conclusions 2, 3, 5.
- *5.* All kernels ran on the current stream, so the reading at :423 comes after them. If a bit was set, the reading raises an error and the call returns nothing. The copies to the host at :422 are complete when they return, and are used only after this reading.
- *6 (a).* One object `block` gives the degree (:392), the modes (:400-401), the band modes (:398), the shares and the closing rule (`groups`, :404), the hold columns and the book (:426). `band` at :426 is the union of the band modes of all forms, as the contract of `free_data_table` asks. The call at :426 stands after all forms, so `info` has their weights. *6 (b).* All forms write into one `info`. The form j of an uncoupled cell has only modes with n = j, so two forms never share a label (n, l) of K₀. They can share the label of a closing matrix: the form j enters it for a row (j, l) and a source s with (s, l) ≥ (0, 0), and the form −j for the mirrored row (−j, −l) and the source −s. In a coupled cell, and for j = 0, both rows stand in one form. This is the case of two rows with one label in (b). `closing_inverse`, conclusion 5, covers it, also for two forms: both have the same object `block` with its closing rule, and the same store of closing matrices. This store lies in `products` under a text as key; `_load_snapshot` takes out only entries whose key is a tuple, so it stays from form to form. `_prepare_modes` enters each K₀ that is used, `closing_inverse` the key of each closing matrix that is used, also if it comes from the store. The separate part A has no `info` and forms no closing matrix. `equality_keys_of_matrices` (:424) replaces each K₀ by its key and changes nothing else. *6 (c).* `tag` and Q are read from `block` after `start_degree`.
- *7.* `products` is a table, never "none" (`cells/block_leaves.py:301`), and `limits` has no entry of that name. So every form has a store and is part B (`cells/cell_form.py:1332-1334`). There `_load_snapshot` puts the two tables of the loaded part A at the end of the list, w_s first, and `_xk_diagonal` returns at once. The inner form of part A has no `info`. The number of calls is that of 1. ∎

*What conclusion 3 carries.* As a statement about F_js it takes for granted what `cell_form` takes for granted. Its use as a bound for the exact form rests on the theorem in `Audit/Common/CellForm.md`. That theorem is relative to its hypotheses. Not proved are (H11), which stands only through the bits of the C library (`Audit/Common/Assumptions.md`, section 8, L10), and (H12), which stands only through the 64-bit keys ([glue]: `Audit/Common/Assumptions.md`, section 8, N27). (H1) has proofs by hand on the page `cells/cell_geometry.md`. (H5) can fail for a cell at the edge of the support, which does not occur on this data (`LIMITS.md`, row 3). The theorem itself is proved by hand and in Lean (`Common.CellForm.leaves_below_form`), relative to these hypotheses.

**Used by.** `RealBlockZero.cell` (:466).

**Open.** Nothing of its own. Handed on: the **[warning]** under `_stack` (page `holds/merge.md`): (H5) can fail for a cell at the edge of the support (`LIMITS.md`, row 3). This does not occur on this data. The theorem of `Audit/Common/CellForm.md`, which leads from F_js to the exact form, is proved by hand and in Lean (`Common.CellForm.leaves_below_form`), relative to its hypotheses (`LIMITS.md`, section 5).

## `RealBlockZero.positions` (lines 428-440)

Integers only. The real form rests on these lists, so this is a short contract.

**Assumes.**
- `layout` is as `RealBlockZero.build` concludes. *`RealBlockZero.build`.*
- K is a list of parts as in `RealBlockZero.complex_leaves`, conclusion 2, for modes j that belong to the leaf `key`, with at most one part 'c', and its size is the number of data columns of the leaf. *Caller: `RealBlockZero.real_leaf` (:452). The size is tested at :450; the modes are chosen at :473.*

**Concludes.** Three outputs: pos₀, pos₁ and signs, one entry for each row r of the complex matrix. Nothing is changed.
1. For a row of mode j and skeleton place t: pos₀ is the place of Re y in the leaf, pos₁ the place of Im y (−1 for j = 0), and sign = +1 for j ≥ 0, −1 for j < 0. Here y is the unknown of the mode |j|. So the complex unknown of the row is Re y + i·sign·Im y. For a data column pos₀ is its place, pos₁ = −1 and sign = +1.
2. All places are −1 or lie in [0, n). For one sign and one p the places ≥ 0 are distinct.
3. A place is met by at most two rows (j and −j), and only for one p.

If a part had a label that the leaf does not contain, its places would be −1 without a message, that is, these unknowns would count as 0. This happens on purpose for the imaginary part of j = 0. For other labels it does not happen: a coupled leaf contains all |j| ≤ J, and in an uncoupled cell the leaf (0, j) gets only the parts ±j (:473). The numbers of places agree: for ±j both sides have the number of columns of T_|j|, and a different number would stop with an error of numpy in `add_real_form`, where places and signs are compared (:160): the signs are made from the sizes in K, the places from the layout.

**Computes.** As in conclusion 1; no rounding.

**Why.** *1.* Let the row r belong to the part (j, 'x', size) of K and have the slot t. `half_lattice`(j, 0) gives (|j|, 0) and the sign, so the list with the name (|j|, 0, 'x', p) is read. By `RealBlockZero.build`, conclusion 3, its entry t is the place of Re y (p = 0) or Im y (p = 1) for the slot t of the mode |j|. The slot t of −j and of |j| name the same datum with conjugate values (the lists for n and −n have the same order). For j = 0 and p = 1 there is no such list, and all entries are −1. For the part 'c' and p = 0 the last `size` entries of the list 'c' are read; as `size` is its length, that is the whole list. For p = 1 there is no list, hence −1. The sign for 'c' is that of j = 0, +1. All parts are joined in the order of K, which is the order of the rows.
*2.* The places are in [0, n) by `RealBlockZero.build`, conclusion 3. Take one sign and one p. The parts with sign +1 are those with j ≥ 0 and 'c', those with sign −1 have j < 0. So different parts of one sign belong to different lists of `build`, and different entries of these lists have different places.
*3.* A place belongs to one entry of one list, so |j|, p and t are fixed by it. Only the rows (j, t) and (−j, t) read it. For j = 0 and for a data column it is one row. ∎

**Used by.** `RealBlockZero.real_leaf` (:452).

**Open.** Nothing.

## `RealBlockZero.real_leaf` (lines 442-462)

**Assumes.**
- Each piece is an item ((h, l), K) as in `RealBlockZero.complex_leaves`, conclusions 2 to 4. *Caller: `RealBlockZero.cell` (:473-474).* Let S denote the Hermitian matrix of its lower triangle.
- The number of data columns of each piece is that of the leaf. *Test: :450.*
- Each entry of the real matrix gets at most 4 summands from all pieces together. *Caller: `RealBlockZero.cell`, conclusion 2: a leaf of a coupled cell has one piece, with at most 2·2 summands; a leaf of an uncoupled cell has at most two pieces with one summand each. That a place is met by at most two rows of a piece is conclusion 3 of `RealBlockZero.positions`.*
- No index fault. *Test: bit 16, read at :476.*

**Concludes.** The output is a new pair (H₀, H₁) of real n×n matrices on the card. The pieces are not changed. Bit 16 may be set. If the call returns, no fault is reported and the high words of the lower triangle are finite:
1. All entries of the pieces were finite.
2. For each real vector x of the leaf: form(H, x) ≤ Σ over the pieces of form(S, v(x)). Here H is the symmetric matrix of the lower triangle of H₀+H₁, and v(x) is the complex vector of the piece given by `RealBlockZero.positions`.
3. |H₁| ≤ u|H₀| entry by entry. The reader of the stored matrix tests this bound (`elimination/kernels/factor.cu:359`).

H need not be exactly symmetric, because the summands of (μ, ν) and (ν, μ) can be added in different order. This does no harm: only the lower triangle is stored (`cells/block_leaves.py:816-818`). That the high words are finite is not tested here for the final matrix. Off the diagonal it follows, because there are at most 4 summands, each below 2¹⁰²⁰. On the diagonal the reader of the stored matrix refuses other values (`elimination/kernels/factor.cu:358-360`, `:130`, `arith/kernels/front_kernels.cuh:622`).

**Computes.** The exact object is the real matrix G of x ↦ Σ form(S, v(x)).
- H starts with zeros. For each piece `add_real_form` adds its real form.
- For each piece: w = `column_weights_of` the diagonal, raised to at least 2⁻⁸ for the data columns (:455-457). (a, b) = `schur_loss`(S, w, w, CR). λ = RN(RN(a+b)·p).
- When all pieces are added, `subtract_loss` lowers the diagonal for each piece: λ_r is taken off at the place of Re and at the place of Im of row r. It stops unless all λ are finite and ≥ 0 (:190).

**Why.** *Error of one entry.* The first summand is added without error. Each of at most 3 more loses at most 9u²(1+u)(|o|+|x|). So the error of an entry is at most 27u²(1+2⁻⁴⁰) times the sum of the absolute values of its summands. *Error of the form.* By conclusion 3 of `schur_loss` with equal weights for Re and Im, the errors of all entries cost at most ½·27u²(1+2⁻⁴⁰)/CR·(A_r+B_r) at the two places of row r. The program takes off A_r+B_r, which is about 9,700 times as much. The constant 4112 is far larger than needed; it would even pay for low words up to 2¹⁵u|h|. *Very small numbers.* If w_r ≤ 1, the two numbers of `schur_loss` together fall short by at most 2⁻¹⁰⁷²; the least amount 2⁻⁶⁰⁰ or the excess above pays for it. If w_r > 1, then |S_rr| ≥ w_r²/4·(1−4u), so the row sum is at least about w_r/4 and nothing is lost in the small range.

**Used by.** `RealBlockZero.cell` (:474). Conclusion 3 is also used by `_pack_form`, conclusion 7 (`elimination/stored_forms.md`), for the leaves that are packed at `elimination/block.py:343`. So it must not be weakened.

**Lean.** `cells.block_zero.RealBlockZero.real_leaf.contract`: conclusions 1, 2 and 3, the third for every entry with a finite high word. A piece is (S, the places, the signs, w) with `Piece.Ok`: signs ±1; the words of S are Hermitian (:453); |l| ≤ 2u|h| (`congruence_pair`, conclusion 3); conclusions 2 and 3 of `positions`; w a power of two, and w² ≤ 8|Re S_rr| if w > 1 (`column_weights_of`, conclusion 2, with the least weight of :457). Also: at most 4 summands for each entry, and `AbsSumsUp` as for `schur_loss`. The weights of :455-457 are not computed in the definition; they come with the piece. The example has one piece of one row, with the matrix 0.

**Open.** Nothing.

## `RealBlockZero.cell` (lines 464-477)

**Assumes.**
- c is an active cell of block 0. *Caller: `cells/block_leaves.py:299-301`; the list of leaves contains exactly the active cells (`RealBlockZero.build`, conclusion 2).*
- fields, products and limits are those of this cell. *Caller: `cells/block_leaves.py:301`.*

**Concludes.** Two outputs: a list of pairs (H₀, H₁) on the host and the record of `RealBlockZero.complex_leaves`. If the call returns:
1. The list has one pair for each leaf of the cell, in the order of `leaves`. The list of files (`cells/block_leaves.py:573-585`) uses the same order.
2. A coupled cell has one leaf, made from its one piece. In an uncoupled cell the leaf (0, j) is made from the pieces j and −j, and for j = 0 from the one piece 0. So each piece is used exactly once.
3. If the high words in the lower triangles of all leaves are finite, then for real unknowns x of the cell the sum of the forms of all leaves is at most the infimum over ξ of F_js from `RealBlockZero.complex_leaves`; in an uncoupled cell the sum of these over j = −J, …, J. In both cases this is the infimum over ξ of sup over the multipliers, inf over the other inner unknowns of the whole formula 𝓔₀. How 𝓔₀ and the formulas of the other blocks lie below the exact form of the cell: `Audit/Common/CellForm.md`, sections 5 and 8. Here the skeleton unknowns of the mode −j are the conjugates of those of j and the data columns are real.
4. No fault was reported by any kernel of this call (:423, :476).

That the high words are finite is not tested here. Off the diagonal they are. On the diagonal the readers of the stored matrix refuse other values (`RealBlockZero.real_leaf`).

**Computes.** As in conclusion 2. The matrices are copied to the host before the fault word is read; the copies are used only if the word is 0.

**Failure.** The caller sets its result for block 0 only after this function has returned (`cells/block_leaves.py:302`). A failure is caught at `cells/block_leaves.py:304-306`; the cell is recorded as failed and the stage stops later (`count/leaf_stage.py:84-89`). An error of numpy or of the library is not caught and ends the worker process.

**Why.** *1.* The loop at :469 goes through `leaves` in order and takes those of c. Each turn adds one pair.
*2.* By `RealBlockZero.build`, conclusion 2, a coupled cell has the one key (0,), and `complex_leaves` gives one piece; the leaf takes it. In an uncoupled cell the pieces have js = (j), so the table at :467 has one entry for each j = −J, …, J. The leaf (0, j) takes the set {j, −j}, that is one piece for j = 0 and two for j > 0. Over j = 0, …, J each piece is taken once. The order inside a set does not matter for `real_leaf`.
*Assumptions of `real_leaf`.* The pieces are items of `complex_leaves`. *Number of summands:* by `RealBlockZero.positions`, conclusion 3, a place is met by at most two rows of a piece, so an entry gets at most 2·2 summands from the one piece of a coupled cell. In an uncoupled cell a piece has one j, so a place is met by one row, and two pieces give at most 2 summands.
*3.* Let x be real unknowns of the cell, y_j = Re y_j + i·Im y_j for j ≥ 0 the skeleton unknowns in it (Im y₀ = 0), y_−j the conjugate of y_j, and d the data columns. By `RealBlockZero.positions`, conclusion 1, the vector v(x) of a piece js is ((y_j)_j, d). As the high words of the leaves are finite, `real_leaf`, conclusions 1 and 2, says that all words of the pieces are finite and that the form of a leaf is at most Σ form(S, v(x)) over its pieces. By 2 the sum over the leaves is the sum over all pieces. By `complex_leaves`, conclusion 3, each term is at most the infimum over ξ of F_js(ξ, (T_|j|y_j)_j, d). For a coupled cell this is the claim. In an uncoupled cell 𝓔₀ is the sum of the formulas for the single j, and each has its own multipliers, its own ξ and its own other inner unknowns (`Audit/Common/CellForm.md`, section 8, item 4). So the sum of the suprema, infima and infima over ξ is that of the sum.
*4.* The reading at :423 found 0, and all later kernels of the call run on the same stream before the reading at :476. That one found 0 too, or the call returned nothing. ∎

**Used by.** `cells/block_leaves.py:301`.

**Open.** Nothing of its own. Handed on: the **[warning]** under `RealBlockZero.complex_leaves`.

## Other functions

| function | lines | class | remark |
|---|---|---|---|
| `re_part` | 49-54 | part of `add_real_form` | says which of Re Y, Im Y is added, and the sign |
| `pow2` | 57-61 | part of `column_weights_of` | power of two from its exponent, tested at :60; not the function that other files import under this name |
| `on_card` | 69-70 | glue | moves an array to the card |
| `part` | 79-81 | part of `add_real_form` | the real or the imaginary part of a pair, without copying |
| `launch` | 106-115 | glue | C function that starts `scaled_sum`; its status is tested at :151 |
| `_pointer` | 119-120 | glue | address of an array |
| `pick` in `add_real_form` | 159-160 | part of `add_real_form` | rows with a place in range and a given sign |
| `_is_selection` | 197-199 | part of `congruence_pair` | the test at :213 |
| `RealBlockZero.__init__` | 254-256 | glue | calls `build` and stores the four results |
| `real_unknown` in `build` | 266-267 | part of `RealBlockZero.build` | the number 2g+p |
| `column_ids` in `build` | 297-319 | part of `RealBlockZero.build` | the data columns of a leaf, with the test at :303-305 |
| `part_positions` in `positions` | 433-437 | part of `RealBlockZero.positions` | one of the two lists of places |
