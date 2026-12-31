# elimination/factor.py

This file eliminates one *front*: a Hermitian matrix A of order n, the sum of several stored parts, minus a small diagonal loss that belongs to each part.
The first k unknowns P are the pivots, the others are called R.
The file finds a triangular factor F and signs s = ±1 with A_PP ≈ F_P·J·F_P\*, J = diag(s), after a small shift on P. It counts the negative signs. On R it gives a form that lies below the Schur complement.
There are two ways. `eliminate_front_dense` works on the whole matrix on one card. `eliminate_front_packed` with the class `PackedFront` keeps the parts and the factor as integers of 96 bits and works in passes, on one or several cards.
The results go to `elimination/numeric.py:313, 321`, and from there to the trees of the blocks and to the last system.
**State.** Every contract has its proof. The dense way leaves nothing of its own. The packed way has one condition marked **[warning]**: that a front has at most 2²⁰ parts (`pending_surplus`; this data keeps it; `LIMITS.md`, row 24). One more condition is taken for granted ([glue]: `Audit/Common/Assumptions.md`, section 8, N27 (f)): that a pass has at most 65,536 rows (`TileElimination.residues_of`; for the trees of the blocks a later test gives it). The program does not guarantee it for every front. That no report is lost (`_Sweep.panel`, `PackedFront.run`) is shown by reading (item (e) there). The proofs use the contracts of the called functions as they stand on their pages.

## Words used on this page

- **Line numbers** without a file name are lines of `elimination/factor.py`.
- **Numbers.** u = 2⁻⁵³. RN rounds to nearest. SF = 1 + 2⁻³⁰ (`arith/front.py:22`). A *pair* (h, l) of doubles stands for h + l.
- **Grid.** b = `bits`; b = 90 in the program (`elimination/numeric.py:28`). A *grid number* is N·2⁻ᵇ with an integer N; for complex matrices N is a complex integer.
- **Blocks and chunks.** The columns of P are treated in blocks of `block` = 512. In the packed way w = 8192 columns (4096 complex) form a *chunk*.
- **Sign list** `neg`: the numbers of the columns with sign −1, increasing.
- **One subtraction** of Z from a pair V gives a pair V' = (h', l'). For each real part: if h' is finite, then h and l are finite, |l'| ≤ u|h'| and |V' − (V − Z)| ≤ (6/5)u²|h'| + 2⁻¹⁵¹(2.01|Z| + |h| + |l|). This is conclusion 1 of `crt_tile` (`arith/residue_product.py:443-464`, on its page). For the subtractions at 814, 943 and 1064 it is conclusions 1 and 2 of the kernel `reconstruct` (`Audit/elimination/kernels/factor.md`).
- **|W|₁** = |real part| + |imaginary part|, for a real number the modulus. This is what `abs_sums` adds up, and it is at least |W|.
- **Two fault words** on each card. The *main word* gets bits from the kernels. The *second word* (`elimination/stored_forms.py:89-91`) gets bits only from Python on the main stream; with several cards `check_flags` also joins the main word into it. `check_flags` (`elimination/stored_forms.py:136-141`) and `raise_if_fault` (`arith/residue_product.py:252-259`) read both. "**No report**" means that no bit was set.
- **Streams.** The *main stream* does the elimination. Three *side streams* (529-537) work at the same time: two check stored rows (`RowFeed`), one loads parts (`_Prefetch`, and 1032-1046). They exist only in the packed way. The dense way uses the main stream alone. The order of work on streams and atomic operations: `Audit/Common/Assumptions.md`, section 3. Memory that Python gives up: section 8, N1; by reading, the main stream has waited for all work of a side stream with a buffer (502, 608, 1102) before the buffer is given up.
- **If a test fails**, the call gives no result. After a reported fault (`ArithmeticFault`), `eliminate_front_packed` (637-643) waits for all streams, clears both words, gives the memory back and passes the exception on. `elimination/numeric.py:346-354` clears the words again and starts the front anew from the same parts, or stops. Nothing that the failed call wrote is read again. A failed `require` is not caught in `elimination/`.

**Three lemmas** for the proofs below. d = 1 for a real and 2 for a complex matrix, so |z|₁ ≤ √d·|z|.

**Lemma 1 (several subtractions at one place).** The pair V_0 = (h_0, l_0) gets R ≤ 2²² subtractions, of Z_1, …, Z_R. V_r is the pair after number r, and ε_r = V_r − V_(r−1) + Z_r is its error. Let the last high word be finite, and let |Z_r| ≤ 1 and |Z_1 + … + Z_r| ≤ 1 for all r. Put K = |h_0|₁ + |l_0|₁ + √d. Then all pairs are finite, and |ε_r|₁ ≤ 1.21·u²·K for each r.
*Proof.* "One subtraction" above goes back from a finite h_r to finite h_(r−1), l_(r−1). So all are finite, and with both parts added
 |ε_r|₁ ≤ (6/5)u²|h_r|₁ + 2⁻¹⁵¹(2.01|Z_r|₁ + |h_(r−1)|₁ + |l_(r−1)|₁).
Let the claim hold for all numbers below r. Since R·1.21u² < 2⁻⁸³, |V_(r−1)|₁ ≤ (1+2⁻⁸³)K and |V_r|₁ ≤ (1+2⁻⁸³)K + |ε_r|₁. By |l_r| ≤ u|h_r| in each part, |h_r|₁ ≤ (1+2u)|V_r|₁. The words of V_(r−1) add up to at most K (r = 1) or (1+3u)(1+2⁻⁸³)K, so the last bracket is at most 4K. As 2⁻¹⁵¹ = 2⁻⁴⁵u², this gives |ε_r|₁·(1−2u²) ≤ u²K·[(6/5)(1+2u)(1+2⁻⁸³) + 2⁻⁴³], and the bracket is below 1.2001. ∎

**Lemma 2 (the same on the diagonal, from the end).** Real parts only. Let |l_0| ≤ u|h_0|, let the last pair be finite with |V_R| ≤ 4 + 2⁻⁵¹, and let |Z_r| ≤ 1 and |Z_(r+1) + … + Z_R| ≤ 1 for all r. Then |ε_r| ≤ 7.3u² for each r, however large V_0 may seem.
*Proof.* All pairs are finite as before. Let g be the largest |V_r|, r = 0, …, R. As in Lemma 1, |ε_r| ≤ (6/5)u²(1+2u)g + 2⁻¹⁵¹(2.01 + (1+3u)g) ≤ 1.21u²(g+1). From V_r = V_R + Σ_(s>r)(Z_s − ε_s) follows g ≤ 5 + 2⁻⁵¹ + 2⁻⁸³(g+1), so g < 5.01 and 1.21(g+1) < 7.3. ∎

**Lemma 3 (from row sums to the inequality).** M and E are Hermitian, C is a Hermitian matrix on R, D = diag(2^(−e_i)), t_i are real numbers, and
 DMD = F J F\* + (0 on P, C on R×R) + diag(t) + E, with Σ_j |E_ij| ≤ loss_i for each i.
Let F_c be column c of F, f_c = D⁻¹F_c, and y_i = 2^(e_i)·x_i. Then for each vector x, the first sum over the c with sign −1,
 x\*Mx + Σ_c |f_c\*x|² ≥ Σ_(i∈P) (t_i − loss_i)|y_i|² + y_R\*(C + diag(t_i − loss_i))y_R.
*Proof.* x = Dy, so x\*Mx = y\*(DMD)y and f_c\*x = F_c\*y. Next, y\*F J F\*y = Σ_c ±|F_c\*y|² is at least minus the sum over the negative c. Last, |y\*Ey| ≤ Σ_ij |E_ij|(|y_i|² + |y_j|²)/2 = Σ_i |y_i|²Σ_j |E_ij|. ∎

**Why the sums of the Z are at most 1.** Each Z at the place (i, j) is Σ F_im s_m conj(F_jm) over some set of columns m, and the sets of the subtractions at one place are disjoint (`TileElimination.eliminate`, conclusion 2). If rows i and j of F have norm ≤ 1 over all k columns, every sum of some of the Z is such a sum again, and by Cauchy and Schwarz it is at most 1.

## `TileElimination.__init__` (lines 137-153)

**Assumes.** 24 ≤ b ≤ 124. *Test:* 670 asks b ≤ 92; `arith/residue_product.py:373` asks both, at the first use. The only real callers give b = 90 (*caller:* `elimination/numeric.py:314, 322`).

**Concludes.** Outputs: the fields of the object. Used by the other sections:
- `row_exp` has 65536 entries, all equal to b. Nobody changes them: `to_integers` does not write to a given vector (`arith/residue_product.py:387`), and no line of this file does.
- `residue_plan` is made for 2b bits, `plan_inverse` for b + 114 bits: `bits_rows` = b + 4 and `bits_inverse` = 110 add up to this. Both are complex exactly if the matrix is complex.
- `neg` and `mag` are empty, `inverses` is empty.

**Computes.** Constants only.

**Why.** Read off from the lines.

**Used by.** 672, 1194.

**Open.** Nothing here. For the length 65536 see `TileElimination.residues_of`.

## `TileElimination.negate_columns` (lines 155-163)

It changes stored remainders in place and returns the same object. Column m of x belongs to the pivot c0 + m. If this pivot has sign −1, all remainders of column m are multiplied by −1, in all channels; all other columns stay. So afterwards row i stands for the integers s_(c0+m)·N_im. This holds for all three kinds of channels, because N, N ± jN' and N + N' change their sign together with (N, N'). The bounds `norm`, `rest`, `int_norm` stay right. Assumptions:
- x holds remainders in −⌊p/2⌋..p−1−⌊p/2⌋. *Called functions:* `to_integers` (`arith/residue_product.py:368-413`); `packed_residues`, conclusion 1 (`elimination/stored_forms.py:386-400`).
- `neg` increases strictly. *Only 252 adds to it:* the last columns of a block, and the blocks are treated from left to right (309 before 311; 783).
- `neg` is complete for the columns of x. *All callers:* 175 (from 217: these columns were finished at 309; from 261: 252 comes before; from 303 and 1317: after all pivots of these columns), 805 (columns of earlier chunks), 935 and 1054 (after all pivots).
- The negative of an 8-bit number other than −128 is exact, and reading and writing the columns of a list of different places changes nothing else (160-162). *Specification: `Audit/Common/Assumptions.md`, section 8, N16; source of PyTorch 2.9.1 for the negative.*

**The number −128.** It occurs only for the modulus p = 256, where the range is −128..127. This modulus is used for real matrices and for complex ones: by a count with the rule of `arith/residue_product.py:63-82`, the plan for 180 bits has 25 real moduli, or 20 of kind 1 and 6 of kind 2, and 256 is among them both times. The right result is −128 again, because 128 ≡ −128 mod 256. No document of PyTorch is known that says so. **It need not be assumed.** Suppose the program stored another 8-bit number. Then only remainders mod 256 are wrong. So the digits of a product N are right modulo P/256, P the product of the moduli (`accumulate_digits`, "One wrong modulus"). Either they are right modulo P too, and nothing is wrong. Or `crt_finish` gives a report: its conclusion "One wrong modulus is always noticed" (both on `Audit/arith/kernels/residue_product.md`). It needs |N| ≤ 4ᵇ; this comes from the tests of the row norms, and if one of them fails, the front is refused anyway. The report, bit 2, is set on the main stream, so it is not lost.

There are two branches: one unbroken run of columns (158-159), or a list of columns (160-162). Both are right for a strictly increasing list. With no negative column nothing changes.

**Open.** Nothing.

## `TileElimination.residues_of` (lines 165-175)

**Assumes.**
- `row_exp` has an entry for each row, that is, at most 65536 rows. *Caller, all call sites:*
  - 217: rows of the pivot part; at most w ≤ 8192 in the packed way (664, 777), at most k ≤ 65536 in the dense way (*test* 1190);
  - 222: at most 16384 (38, 220-221); 261, 303: at most `block` = 512 (299);
  - 1317: at most 32768 (1315-1316); 1320: at most 4096 (1318-1319);
  - 938: all rows of one pass over R, up to `pass_rows_x`. For the trees of the blocks a later test gives the limit (`checks/clauses.py:906-913`). For the last system it is *taken for granted ([glue]: `Audit/Common/Assumptions.md`, section 8, N27 (f))*.
- The contract of `to_integers`, without `quantise` and without inner exponents. *Called function:* `arith/residue_product.py:368-413`. So `arith/residue_product.py:390` is not executed here.
- The sign list is complete for these columns if c0 is given. *See `TileElimination.negate_columns`.*
- Both words are read before the result of the front is used. *Caller:* 848, 969, 1147 (packed), 1291 (dense). All this work is on the main stream.

Nothing is assumed about the entries.

**Concludes.** Outputs: the row integers x; bit 4 of the second word; bits 1 and 4 of the main word. h and l are not changed. If there is no report:
1. each entry is exactly a grid number N_im·2⁻ᵇ;
2. Σ_m |N_im|² ≤ 4ᵇ for each row i, summed over the columns that were given;
3. without c0, x holds the remainders of N_im; with c0, those of s_(c0+m)·conj(N_im).

So for two such objects with the same columns, one with and one without c0, the number Z_ij = Σ_m F_im s_m conj(F_jm) formed from them has |Z_ij| ≤ 1 (Cauchy and Schwarz). This is the reason for |Z| ≤ 1 in all sections up to `_Sweep.recurse`. For products over several chunks the tests of the sums q are used, see `_flag_unless`.

**Computes.** N = h·2ᵇ + l·2ᵇ, each word rounded to an integer; the test that nothing was lost in the rounding (`rest` = 0); then the signs.

**Why.** Conclusions 2, 3 and 5 of `to_integers` hold with s_i = b. If `rest` is not a number, `rest` ≠ 0 is true and the bit is set too. If `rest` = 0, the entry is N·2⁻ᵇ exactly.

**Used by.** 217, 222, 261, 303, 938, 1317, 1320.

**Open.** Nothing.

## `TileElimination.eliminate` (lines 191-196)

It starts `_Sweep.recurse` on all K columns of D. There are two cases.

**Assumes.**
- *First pass* (`first` = True; B, rB, rC absent): D is a square pair of order K. Its lower triangle gives a Hermitian matrix. *Caller:* 828 (one chunk; all cards hold the same copy, 819-825), 1220 (all pivots, K = k). What stands above the diagonal is not used as data. That the diagonal is real is not needed: an imaginary part stays in W_ii and is counted in the sums.
- *Second pass* (`first` = False): the rows of D hold the factor F of these columns, with zeros or old numbers above the blocks of the diagonal, and `inverses` has an entry for each block of columns. *Caller:* 838 after 828, same D and g0; 947, D read back from the store at 944, same columns and block; 1253 after 1220. That D holds grid numbers is tested again (303, 217). That it is the *same* F as in the first pass is a conclusion of `PackedFront.pivot_tiles` and `PackedFront.rows_of_x`: the stored rows are exact (`FactorStore.store`).
- g0 is the number of the first column of D among all pivots. *Caller:* j0 at 828, 838, 947; 0 at 1220, 1253.
- g0 is a multiple of `block`, and the cut into blocks is the same in both passes. *Test* 669: w is a multiple of `block`. *Reading:* the cut depends only on K and `block` (299, 308).
- The sums rD, rB, rC, qB have one place for each row, or each column for rC. *Caller:* 826-827, 837-840, 928 and 947-949, 1203 and 1220, 1253-1254.
- Both words are read later. *Caller:* as in `residues_of`.

Nothing is assumed about the size of the entries, about the candidates or about the stored inverses.

**Concludes.** M is D in the first pass and B in the second. V_ij is the pair at the place (i, j) of M at the call. Q is the set of places that are treated: 0 ≤ j ≤ i < K in the first pass, all places of B in the second. Outputs:
- **M**, overwritten by F. In the first pass F is full inside each block of the diagonal. Above these blocks the old numbers stay; F counts as 0 there, and the callers read it so (`FactorStore.store`; 1259-1273; 1284-1287).
- **`neg`** gets the columns with sign −1 (first pass only). **`inverses`** and **`mag`** grow; both are only proposals or information (panel, 887, 1232; `elimination/numeric.py:369-372`).
- **rD** (first pass), **rB**, **rC** (second pass) and **qB** grow.
- the returned number ρ ≥ 1; bits of both words.

If there is no report:
1. all entries of F are grid numbers, and every row of F has Euclidean norm ≤ 1 within one block of columns;
2. at each place (i, j) of Q there have been R_ij subtractions, starting from V_ij, 1 ≤ R_ij ≤ ρ, each of a number Z with |Z| ≤ 1; the sum of all Z is Σ_m F_im s_m conj(F_jm), where m runs from 0 to the end of the block that contains j. Each Z is the part of this sum over some of the columns m, and no column comes twice;
3. let W_ij be the high word of the last pair, before F was written there. The value v of this last pair has |v|₁ ≤ (1+u)|W_ij|₁. In the first pass rD_a grows by at least the sum of |W_ij|₁ over all places of Q in row a or in column a; a place (a, a) counts once. In the second pass rB_i grows by at least Σ_j |W_ij|₁ and rC_j by at least Σ_i |W_ij|₁; `PackedFront.pivot_tiles` needs |·|₁, not only the modulus;
4. qB_i grows by the sum of RN(ν²) over the blocks of columns (in the first pass only the blocks that meet the row), added with RN, where ν ≥ the Euclidean norm of the integers of row i in this block.

If one of the pairs is not finite, W_ij or a later sum is not finite, and the front is refused at 1148 or 1292.

**Computes.** The factor of a Hermitian matrix with signs, block by block, and what is left over: M − F·J·F_D\*.

**Why.** This is the conclusion of `_Sweep.recurse` for j0 = 0, j1 = K.

**Used by.** 828, 838, 947, 1220, 1253. The callers add 1 to ρ in the packed way for the subtraction at 814 or 943.

**Open.** Nothing.

## `_Sweep.update` (lines 214-233)

**Assumes.**
- The columns j0..jm of M and the rows jm..j1 of D in these columns hold F, and their signs are in the list. *Caller:* 310, after 309. In the second pass D holds F already (see `eliminate`).
- `row_exp` is long enough. *Caller: this function* cuts the rows of M in strips of at most 16384 (220-221); for the rows of D see `residues_of`, 217.
- The contracts of `modular_tile` and `crt_tile`. *Called functions:* `arith/residue_product.py:416-440, 443-464`. Both factors have the same columns j0..jm and the same plan.

That the entries are grid numbers and that |Z| ≤ 1 is not assumed: `residues_of` tests it.

**Concludes.** Outputs: the pairs of M at the places (i, j) with jm ≤ j < j1, in the first pass only for j ≤ i; bits of both words. No other place changes. If there is no report, each of these places has had exactly one subtraction, of Z_ij = Σ_m F_im s_m conj(F_jm) with j0 ≤ m < jm, and |Z_ij| ≤ 1.

**Computes.** M − F·J·F_D\* for these columns. The products are formed exactly, in tiles of 4096 rows and 8192 columns (4096 complex), and subtracted once.

**Why.** The strips and tiles are disjoint and cover all these places. In the first pass a tile ends at the last row of the tile and of the strip (223, 227). It gets the distance i − j of its corner exactly if it has places above the diagonal (228), and then only places on or below the diagonal are written. A tile without this number has j_end − 1 ≤ i, so all its places lie on or below the diagonal. The factors are not changed, because the columns j0..jm and jm..j1 are disjoint.

**Used by.** 310.

**Open.** Nothing.

## `_Sweep.diagonal` (lines 235-270)

**Assumes.**
- 1 ≤ j1 − j0 ≤ `block` = 512, so `row_exp` is long enough. *Caller:* 301 with 299.
- The contracts of `to_integers`, `product_of_integers` and `abs_sums`. *Called functions:* `arith/residue_product.py:368-413, 467-496`; `arith/front.py:34-46`.
- The blocks come from left to right. *Caller:* 309-311; the chunks at 783, 828. This keeps the sign list increasing.
- No kernel of a side stream is started between 243 and 250, where another main word is in place. *Reading:* one Python thread runs this code, and inside this part it calls only `candidate_factor` and `indefinite_candidates`, which start nothing on a side stream. Kernels that were started before keep the address of the old word. The reading threads of `elimination/block.py:271-309` may run at the same time, but they only copy leaves and unfold triangles and use no fault word.

**Nothing is assumed of the candidates** Lc and Tc (177-189, 59-125), nor of their signs. Any numbers may stand there.

**Concludes.** G is the Hermitian matrix given by the lower triangle of the block j0..j1 of D at the call. Outputs:
- the whole block of D, now F, also above the diagonal;
- `neg`: the last n_neg columns of the block are added, 0 ≤ n_neg ≤ j1 − j0;
- qB and rD in the rows j0..j1;
- the returned object: the row integers of s_m·conj(F_im) for this block;
- `inverses[g0 + j0]`: a proposal, with inner exponents between −200 and 200 (241); `mag`: information;
- bits of both words. What the candidates report is thrown away (243).

If there is no report:
1. F has grid numbers as entries, and each row of F in this block has Euclidean norm ≤ 1;
2. for each place j ≤ i one subtraction of Z = (F·J·F\*)_ij from G_ij gives a pair with high word W_ij and |value|₁ ≤ (1+u)|W_ij|₁;
3. rD_i grows by at least Σ_j |W_ij|₁ over the whole Hermitian row i of the block;
4. qB_i grows by RN(ν_i²), ν_i ≥ the Euclidean norm of the integers of row i.

*Branches.* All diagonal entries negative: a factor of −G is proposed, and all signs are −1. Some pivot was raised: the proposal comes from `indefinite_candidates`, with the signs in its order. Otherwise all signs are +1. All three are covered, because the conclusion does not depend on how F was found. The signs that are used in Z are those in the list (252 comes before 261).

*Entries that are not finite.* A candidate that is not finite is reported by `to_integers`. If G is not finite, W is not finite, then rD, and the front is refused at 1148 or 1292. The eigenvalue routine at 81 may also raise an error of the library. Nobody in `elimination/` catches it; the unit ends without a result.

**Computes.** F = Lc rounded to the grid; the exact product; the remainder G − F·J·F\*, of which only the high word is kept; the sums of |W|₁.

**Why.** After 259 the array Lc holds N·2⁻ᵇ (conclusion 6 of `to_integers`). 261 reads the same numbers again, conjugated and with signs; if one were not on the grid, there would be a report (`TileElimination.residues_of`, conclusion 1). The block G is unchanged until 267, because the candidates work on copies (180-182, 67). |value|₁ ≤ (1+u)|W|₁ is conclusion 2 of `crt_tile`, with |lo| ≤ u|out| for each part. The sums are the conclusion of `abs_sums` with `diag` = 0.

**Used by.** 301.

**Open.** Nothing.

## `_Sweep.panel` (lines 272-295)

**Assumes.**
- rb holds the row integers of s_m·conj(F_jm) for the block j0..j1. *Caller:* 306, from 301 (`diagonal`) or 303 (`residues_of` with c0).
- The rows i0..m of M do not contain the block itself. *Caller:* 304: i0 = j1 in the first pass; in the second pass M is another matrix.
- `inverses` has an entry for this block. *Caller:* see `eliminate`; if it is missing, Python raises an error and there is no result.
- The rows are cut in strips of at most 16384, so `row_exp` is long enough. *Lines* 281-282.
- The contracts of `to_integers`, `product_of_integers`, `abs_sums`, as in `diagonal`. The inner exponents are at most 200 in modulus (241).

**Nothing is assumed of the stored inverse**, nor of the product X formed with it.

**Concludes.** B is the pairs in the rows i0..m and the columns j0..j1 of M at the call. Outputs: these places, now F; qB in these rows; rD in the rows i0..m and j0..j1 (first pass), or rB in the rows and rC in the columns (second pass); bits of both words. If there is no report:
1. F has grid numbers as entries, and each row of F in this block has Euclidean norm ≤ 1;
2. at each place one subtraction of Z = Σ_m F_im s_m conj(F_jm), j0 ≤ m < j1, from B_ij gives a pair with high word W_ij and |value|₁ ≤ (1+u)|W_ij|₁;
3. the sum of row i grows by at least Σ_j |W_ij|₁, the sum of column j by at least Σ_i |W_ij|₁;
4. qB_i grows by RN(ν_i²) as in `diagonal`.

**It erases no report of a side stream.** The calls of `to_integers` at 277 and 285 give inner exponents, and then `arith/residue_product.py:390` changes a word in separate steps. This is the second word, which gets bits only from Python on the main stream. The main word is changed only by atomic operations of kernels while the side streams work (`Audit/Common/Assumptions.md`, section 8, N27 (e)).

**Computes.** X ≈ B·T\*, T the stored inverse, with integers of 94 and 110 bits; F = X rounded to the grid; the exact product; the remainder B − F·J·F_D\*, of which only the high word is kept; the sums.

**Why.** As for `diagonal`, with `abs_sums` without `diag`. The strips are disjoint and cover i0..m, so each place counts once in its row and once in its column.

**Used by.** 306.

**Open.** Nothing.

## `_Sweep.recurse` (lines 297-311)

**Assumes.**
- 0 ≤ j0 < j1 ≤ K, and j0 is a multiple of `block`. *Caller:* 196 (j0 = 0; K ≥ 1 because each chunk has at least one column, 777, and k ≥ 1, 1190), 309 and 311 (jm − j0 is a multiple of `block`, and j0 < jm < j1).
- In the second pass D holds F and `inverses` is filled for these columns. *See `eliminate`.*
- For the call at 311: the product of the columns j0..jm has been subtracted from the columns jm..j1. *Line* 310.
- The contracts of `update`, `diagonal`, `panel` and `residues_of`.

**Concludes.** Outputs: as in `eliminate`, for the columns j0..j1 only, and the returned number ρ ≥ 1. V_ij is now the pair at the start of *this* call. If there is no report, conclusions 1 to 4 of `eliminate` hold for these columns, with m running from j0 to the end of the block that contains j. In the first pass the rows are those ≥ j0 (on or below the diagonal).

**Computes.** One block or less: `diagonal` in the first pass, or the stored factor read again in the second; then `panel` for the rows below, if there are any. More than one block: left half, `update`, right half.

**Why.** Induction on the number t of blocks. For t ≥ 2 the left half has ⌊(t+1)/2⌋ blocks, so between 1 and t − 1. A place in the left half is treated only by the left call. A place in the right half gets one subtraction of the columns j0..jm from `update` and then those of the right call; together m runs from j0 to the end of its block, each m once. Hence R_ij ≤ max(left, 1 + right), the returned number; one block gives 1.

**Used by.** 196, 309, 311.

**Open.** Nothing.

## `FactorStore.gather_map` (lines 374-389)

For places p0 ≤ p < p1 of the front it returns four things: a list `where`, a number `per_rank`, the number a of own rows of this card with a place < p0, and the number of own rows of this card with a place in p0, …, p1−1. `per_rank` is the largest such number over all cards. **What the callers use:** let each card hand in `per_rank` rows, beginning with its own row number a, and let these be joined in the order of the cards. Then the row of place p0+m is the joined row `where`_m. Reason: `FactorStore.place` (`:341-345`) numbers the own rows of each card 0, 1, 2, … in the order of their places. So the rows of one card in the range are consecutive, and `where`_m = (card)·`per_rank` + (own number − first own number of this card in the range). Rows that a card hands in beyond its share are never named. Assumptions: p0 < p1 ≤ n (*callers `:440, 480` with the requests at `:800, 871, 918, 1003`, and `:778, 786`*); every card has the same owner list (*`:340`*); an assignment with a repeated index leaves the last value, so that the line `:384` finds the first own number (*specification: `Audit/Common/Assumptions.md`, section 8, N14; source of NumPy 2.5.5*). The result is kept for the next call with the same p0, p1; `place` empties this store (`:351`). Whole numbers only. A wrong place would be found by the check number in `RowFeed._issue`, but not at `:825`, where the diagonal tile is collected.

*The assignment with a repeated index* (`:384`). The documents of NumPy do not agree. The introduction ("quickstart") says that the last value stays. The page on indexing says that in general no order is guaranteed. So the source of the version decides, and another version needs a new look at it ([places](../Common/Sources.md#n14)). If another value stayed, `where` would name wrong rows. With one card `where` is not used. With several cards the stored rows of the same range are in most cases read back later with the same list, and then the check number in `RowFeed._issue` would show it; the tile at `:825` itself is compared with nothing but the random test (`:1151`). *Relied on by:* `RowFeed._issue`, `PackedFront.pivot_tiles`, `PackedFront.rows_of_x`, `PackedFront.schur_complement`. *Certified run:* uses it if there are several cards, as in the certified run. The smallest own number of each card, found without such an assignment, would make this independent of NumPy.

**Open.** Nothing.

## `FactorStore.store` (lines 397-409)

**Assumes.**
- H, L hold the rows a..a+m of this card for the columns of chunk c; their width is that of the chunk (353-354). *Caller:* 844 (part A, width j1 − j0), 958 (part B, cut to min(w, k − cw) columns). The rows are increasing positions `own` (346).
- The place for these rows exists. *Caller:* 676 and 898 allocate all rows from `first_row` on; a runs in passes from there (780, 789; 911).
- The staging buffer holds m rows, if the store is in the memory of the host. *Caller:* 772 (`rows_max` rows) and 908 (`rows` rows), each with the row length of chunk 0, which is the largest.
- The main word is read before the stored rows are used for a result. *Caller:* 848, 969.

That the entries are grid numbers is not assumed; it is tested.

**Concludes.** Output: the stored words of these rows; bit 4 of the main word. For the row with position i, put lim = (⌊i/`block`⌋ + 1)·`block` − cw. If there is no report:
1. for each column x < lim the stored integer is N = (h + l)·2ᵇ exactly, |N| ≤ (3/2)·2ᵇ, for each real part;
2. for each column x ≥ lim the word of the number 0 is stored. For part A these are the places above the block of the diagonal, where F counts as 0. For part B there are none, because i ≥ k;
3. the row ends with a check word: key(i, c) + Σ_x hash(x)·hash(words at x) mod 2⁶⁴, over the columns x < lim.

The bit cannot be erased by `_Sweep.panel`: both run on the main stream, one after the other.

**Computes.** h·2ᵇ and l·2ᵇ, both tested to be integers, added in 128 bits, written as three words of 32 bits. If the store is in the memory of the host, the words go to the staging buffer first and are copied (409).

**Why.** The kernel sets the bit unless both rests are 0, |h·2ᵇ| ≤ 2ᵇ and |l·2ᵇ| ≤ 2ᵇ⁻¹ (`elimination/kernels/factor.cu:130, 139`); a number that is not a number fails. |N| < 2⁹⁵ fits into 96 bits for b = 90. The copy at 409 is on the main stream and does not wait (`Audit/Common/Assumptions.md`, section 8, L12); every reader is a `RowFeed`, which waits for the main stream when it is made (450), after all rows that it asks for were stored.

**Used by.** 844, 958.

**Open.** Nothing.

## `RowFeed._issue` (lines 453-496)

A `RowFeed` hands stored rows of F to the main stream, one request after the other, in two buffers. A request is: own rows x0..x1 ('o'), or the rows with positions x0..x1, collected from all cards ('g'), always for one part and one chunk c.

**Assumes.**
- The rows were stored by `FactorStore.store` before the feed was made. *Caller:* 800, 801 (chunks before J, stored at 844 in earlier rounds), 871, 918 (part A, complete after `pivot_tiles`), 1003, 1005 (part B, complete after `rows_of_x`), 1116 (both). The side stream waits for the main stream at 450.
- The buffers are large enough. *Lines* 435-446: the largest request of the list.
- All cards make the same 'g' requests in the same order. *Caller:* the lists at 800, 871, 918, 1003 depend only on the numbers of the front that are equal on all cards; the numbers of passes are taken from the largest card (758, 899, 984).
- The user of request i − 2 has called `done` before request i is issued, and does not use the rows afterwards. *See `RowFeed.done`.*

**Concludes.** Outputs: `out` (address of the rows, row length, words for each column plane, the map from row to place, number of rows, width of the chunk), the event `ready`, the counter `issued`; bit 16 of the main word, set on a side stream. If there is no report and the memory and the copies are right (`Audit/Common/Assumptions.md`, section 3, and section 8, L12):
1. the words handed on are those that `store` wrote for these rows and this chunk. So column x of the row with position i holds F·2ᵇ for x < lim and 0 for lim ≤ x < width;
2. in any case the check word fits to the words (as a sum mod 2⁶⁴), and all words from lim to the width are the word of 0.

If no request is left, nothing happens. Zero rows: the kernel is not started, nothing is claimed.

No line erases this report before it is read (`PackedFront.run`).

**Computes.** The place of the rows; a copy from the memory of the host or from the other cards, if needed; then the check for each row.

**Why.** Conclusion 2 is the test of the kernel (`elimination/kernels/factor.cu:152-179`). Conclusion 1 rests on the specification of memory and copies, not on the test, because different words can have the same sum. The map: the positions x0..x1 on one card are consecutive own rows, so a row stands at owner·`per_rank` + (own number − first own number) (374-389).

**Used by.** 451, 501.

**Open.** Nothing of its own.

## `RowFeed.next` (lines 498-503)

It returns `out` of the oldest request that is not yet done, and issues the request after it. The main stream waits for the event of the returned request. So the rows are complete, and the report of this request is in the main word, for everything that the main stream does later. All requests of all feeds are fetched (804-810, 873-880, 929-940, 1042-1052, 1118-1119). So all reports of side streams are there when the word is read at 848, 969, 1147. Assumption: each `next` is followed by one `done` before the following `next`. *All callers:* 805-810, 874-882, 933-945, 1047-1055, 1119-1121.

**Open.** Nothing.

## `RowFeed.done` (lines 505-509)

It records an event on the main stream and counts one request as finished. The side stream waits for this event before it writes to the same buffer again (465-466). Assumption: all kernels that read the rows were started on the main stream before this call, and nothing reads the rows later. *All callers:* 806, 810 (after `packed_residues`, which makes its own remainders), 876, 882 (after `unpack_rows` into another matrix), 936, 945, 1050, 1055, 1121. So no buffer is overwritten while it is read.

**Open.** Nothing.

## `pending_surplus` (lines 560-566)

**Assumes.**
- The unknowns of each part lie in `ids`, both increasing and without repetition. *Test* `elimination/stored_forms.py:538`, made before: 681 for 684 and 967; `elimination/numeric.py:245` for `elimination/numeric.py:249`. That they increase: *`symbolic_fronts`, conclusion 2, for the front; for the parts the section of `Addend.__init__` (`elimination/stored_forms.py`).*
- The loss `sur` of each part is ≥ 0. *Test* `elimination/stored_forms.py:606-608` for a part read from a file or from a saved table; otherwise the makers of a part: `PackedFront.conclude` (1157), `pack_form` (`elimination/stored_forms.py:490`) and `form_from_pieces` (`elimination/stored_forms.py:748, 804`). Their sections conclude it: conclusion 5 of `PackedFront.conclude`, 4 of `_pack_form`, 2 of `form_from_pieces`. `_pack_form` does not say that a loss is finite. This is not needed: a loss that is not finite gives v that is not finite, see below.
- No loss disappears by underflow. The power is 0 only for `expo` − e ≤ −538. *Test* `elimination/kernels/factor.cu:202-205`, made when the part is loaded: on the diagonal it reports `expo` − e < −304. Even if this report is erased, the lost term is at most `sur`·2⁻¹⁰⁷⁶, and the added 2⁻⁹⁰⁰ is larger if `sur` ≤ 2¹⁵⁰.
- There are at most 2²⁰ parts. *No line tests it; on this data it is so, see Open.*

**Concludes.** One output v, with one number for each unknown of `ids`. p_i = Σ_t `sur`_(t,i)·4^(`expo`_(t,i) − e_i) is the exact loss in the units e, summed over the parts t that contain i. If v_i is finite, then v_i ≥ (1 + 2⁻³¹)·p_i and v_i ≥ 2⁻⁹⁰⁰. The callers use:
- v_i ≥ p_i at 1062 and at `elimination/numeric.py:249`, where v is taken off the diagonal;
- the factor 1 + 2⁻³¹ at 773 and 796, where RN(v_i + δ) is taken off at once: RN(v_i + δ) − p_i is still above each double that is below δ.

If v_i is not finite, the diagonal is not finite and the front is refused: at 1148 or 1292 for a pivot, by `elimination/kernels/factor.cu:130` for a row of R in the packed way, at 1292 or by the same kernel in the dense way.

**Computes.** S_i = the sum with RN; v_i = RN(RN(S_i·SF) + 2⁻⁹⁰⁰).

**Why.** Each part adds at most once to the place i, so there are T roundings for T parts, and S_i ≥ (1 − Tu)·p_i up to the underflow. With T ≤ 2²⁰: (1 − 2⁻³³)(1 + 2⁻³⁰)(1 − u)² > 1 + 2⁻³¹. The products with a power of two are exact or lose at most 2⁻¹⁰⁷⁵ each; 2⁻⁹⁰⁰ pays for that.

**Used by.** 684 (first exponents, for the pivots), 967 (last exponents, for R), `elimination/numeric.py:249`.

**Open.**
- **[warning]** No line tests the number of parts of a front. v_i ≥ p_i holds up to about 2²³ parts, the factor 1 + 2⁻³¹ up to about 2²². The memory does not exclude more: a part of order 1 is small. *Certified run:* cannot reach it on this data. A front has at most as many parts as the whole elimination has leaves; the reason stands under Open of `eliminate_fronts` (`elimination/numeric.md`). There are at most 81 leaves in the real stage of the last system, at most 89 in the complex stage, and at most 44,716 in a block (`LIMITS.md`, section 0 and row 24). All are far below 2²⁰ = 1,048,576. What is missing is a test for other data.

## `_pass_range` (lines 569-571)

Exact. It returns the range number `index` of the rows start..end, cut into pieces of `length` rows: from min(end, start + `index`·`length`) to min(end, start + (`index`+1)·`length`). For `index` = 0, 1, ..., t − 1 the ranges are disjoint and in order, some may be empty, and they cover start..end if t·`length` ≥ end − start. Assumptions: `length` ≥ 1, start ≤ end, and t large enough. *All callers:* 780 and 789 (t from 756-759: the largest number of rows of one card, divided by the same length and rounded up); 911 (909-910: `rows` is made smaller only as far as t·`rows` ≥ `per_rank`); 989 (984-986, in the same way). In each case end − start is the number of own rows from the first wanted position on, which is at most that largest number. The callers use that each own row is treated exactly once; `PackedFront.pivot_tiles` also uses that 780 and 789 give the same ranges.

**Open.** Nothing.

## `_Prefetch._load` (lines 589-602)

It loads pass i. A pass (a, c, c0, c1, rows) means the own rows a..c and the columns c0..c1 of the front.

**Assumes.**
- c − a ≤ rows, and the buffers hold the largest pass. *Caller:* 781, 912; line 584.
- The parts in `addends` carry the exponents e that belong to these passes. *Caller:* 681 for both uses (782, 912); 966 changes them only after the last pass.
- When pass i is loaded, the main stream has started all work on pass i − 2, which used the same buffer, and nothing reads that matrix later. *Caller:* `_Prefetch.next` loads pass i when pass i − 1 is asked for (791, 915). By then the callers have copied what they keep (819, 844, 956, 958). The side stream waits for all this work (594).
- The contract of `Addend.add_into`. *Called function:* `elimination/stored_forms.py:560-596` and its kernel `elimination/kernels/factor.cu:181-239`. What stands below is concluded there: conclusions 1 to 4 of `Addend.add_into` and 1 to 6 of `unpack_rows`.
- The front uses the rows only after `_Prefetch.next`, and the main word is read later. *Caller:* 848, 969.
- The report is not erased. *By reading:* the `panel` of the pass before can run beside this load, but it changes only the second word in separate steps (`Audit/Common/Assumptions.md`, section 8, N27 (e)).

**Concludes.** Outputs, all made on a side stream: the matrix Q in buffer i mod 2 and the event that it is ready (`pending`); `amax`; the checksums of the parts; bit 4 of the main word. If there is no report:
1. for an own row r with position i and a column j ≤ i: Q starts from 0, and for each part t that contains i and j the exact number X_t = N·2^(d_i + d_j − 92) is added; here d = `expo` − e for this part and N is the stored integer. Each addition of X to a pair (h, l) has an error of at most 3u²(1+4u)(|h| + |x|) for each real part, x = RN(X);
2. all other places of Q in the rows a..c are 0, also above the diagonal;
3. `amax` of the row is at least |h| + |x| at each such addition, where h and x are the high words; for complex numbers at least the sum of this over the two parts;
4. each stored word of a part in these rows and columns is counted once in the checksum of the part. 1144-1146 compares the sum over all passes with the stored value.

Bit 4 is set if an exponent d_i + d_j − 92 lies outside −700..600. The kernel then uses the factor 1, so Q is **wrong**, not only inexact. Entries that are not finite cannot come up: each number is at most 2⁶⁹⁵.

If no pass i exists, nothing happens.

**Computes.** The sum of the parts, scaled by 2^(−e_i−e_j), for these rows and columns.

**Why.** Scaling is exact, because |N| ≤ 2⁹⁵, N is split into two doubles without error, and the exponent is ≥ −700. The error of an addition and conclusion 3 are those of the kernel.

**Used by.** 587, 607; the passes come from 782 and 912. `schur_complement` loads its passes itself (1032-1040).

**Open.** Nothing.

## `_Prefetch.next` (lines 604-609)

It returns the matrix of the next pass, starts to load the pass after it, and lets the main stream wait until the returned matrix is complete. So `amax`, the checksums and bit 4 of the returned pass are there for everything that the main stream does later. Assumption: it is called once for each pass, in order. *All callers:* 791 in the double loop 783-789, which is the order of the list made at 776-781; 915 in the loop over the same list (911-913). Then all passes are waited for before the main word is read at 848 and 969. The main stream changes `amax` at 926 only in the rows of the current pass, while the side stream changes it in the rows of the next one.

**Open.** Nothing.

## `_flag_unless` (lines 617-620)

**Assumes.** The second word is changed only on the main stream, and it is read later. *Reading:* it is changed at 172, 620 and `elimination/stored_forms.py:139-140`, always on the main stream; no kernel gets its address. *Caller:* read at 848, 969, 1147, 1291. Nothing is assumed about the values that were compared.

**Concludes.** Output: bit 4 of the second word of this card. If no bit is set, every entry of `ok` was true. So:
- 847, 968, 1134, 1274: RN(q_i·SF) ≤ 4ᵇ for each row that is tested, and q_i is a number. The right side is an exact double (b = 90). With `eliminate`, conclusion 4, this gives Σ_m |N_im|² ≤ 4ᵇ over *all* columns m that were added into q_i, if there were fewer than 2²¹ additions: each row of F has norm ≤ 1. There are at most k/512 + (number of chunks) additions.
- 1134-1135: also each entry of `amax` is ≤ 8 (real) or 16 (complex).

**Computes.** "All true" gives 0, otherwise 4; this is combined with the word.

**Why.** A comparison with a number that is not a number is false, so the bit is set. An empty list counts as true: a card without rows has nothing to report. With several cards `check_flags` joins the words of all cards; the dense way has one card.

**Used by.** 847, 968, 1134, 1274.

**Open.** Nothing.

## `_tile_limits` (lines 623-628)

It gets a list `lim` of whole numbers and the number m of rows, and cuts the rows 0, …, m−1 into tiles of 128. For each tile it returns the entry of `lim` at the last row of the tile (at row m−1 for the last tile). For m = 0 it returns nothing. If `lim` does not decrease, the returned number is the largest limit in the tile. *Caller (`:803`, `:1030`): there lim_i is the place of row i in the front plus a constant, and the rows of one card are listed with increasing places (`FactorStore.place`, `:341-346`).* What the callers use: let row i need only the entries with column j < lim_i. If the first column of a tile of 128 rows and 256 columns is not below the returned number, then no row of the tile needs an entry of it. `elimination/stored_forms.py:317-319` leaves out exactly these tiles. The numbers in a tile left out are not defined, but `reconstruct` writes only entries with j < lim_i (`elimination/kernels/factor.cu:289-299`), so they are never used. Whole numbers only, no rounding. **Open.** Nothing.

## `eliminate_front_packed` (lines 631-643)

**Words.** They hold for all sections of this part.
- Lines: `:123` in code type is a line of this file; :123 in plain type is a line of the file named just before it.
- u = 2⁻⁵³, SF = 1+2⁻³⁰, δ = the argument `delta`, d = 1 for a real and d = 2 for a complex front. RN, RU, RD: rounding to nearest, upwards, downwards.
- A *stored form* t has a list of unknowns, whole numbers Z_t on and below the diagonal (one for each real part), exponents e_t and losses s_t. It stands for the Hermitian matrix S_t with entries 2^(e_t,i + e_t,j − 92)·Z_t,ij, minus s_t,i·4^(e_t,i) on the diagonal. On the diagonal only the real part of Z_t counts.
- The *front* has n unknowns, the list `ids`. The first k are the *pivots* P, the others are R. N is the number of parts (the list `forms`). M is the sum of all S_t, each extended by zeros.
- The front has its own exponents e and is scaled with D = diag(2^(−e_i)). All work is done on DMD.
- The *factor* F is a matrix n×k, with *signs* J = diag(±1). Its entries are whole multiples of 2⁻⁹⁰. Pivots are taken in blocks of 512. F_ij = 0 if the block of i comes before the block of j. Inside a diagonal block F may be full.
- G is the number of cards. Unknown i belongs to one card (`elimination/stored_forms.py:116-117`), its *own* unknown there. w = 8192/d is the width of a *chunk* of pivots.
- The *fault word* is a number on the card. A kernel that sees a failure sets a bit in it. There is a second word, written by PyTorch on the main stream. If a word read later is not 0, the call stops with the exception `ArithmeticFault`.

**Assumes.**
- N ≥ 1, and all parts are real or all are complex. *Caller `elimination/numeric.py:313`: the list is built at :278-297, all with the type `cx` of the elimination. With N = 0 the line `:654` fails: no result.*
- `ids` and the unknowns of each part are strictly increasing, and those of each part lie in `ids`. *Caller: the fronts come from `elimination/symbolic.py:122`, which sorts different numbers. Tests: `elimination/stored_forms.py:538` (they lie in the front), :542 (the rows of a part are own rows).*
- The losses s_t are ≥ 0 or "not a number". *Makers of the parts: `PackedFront.conclude` (conclusion 5), `_pack_form` (conclusion 4 there), `form_from_pieces` (conclusion 2 there), and `checked_meta` (`elimination/stored_forms.py:606-608`) for all forms that are read or relabelled.* That they are finite is not assumed: otherwise the front is refused, see `pending_surplus`.
- **Nothing is assumed about the size of the whole numbers.** Entries that are too large stop the call (`:1135`, `:847`, `:968`).
- 0 < k ≤ n. *Test `:669-671`; also the caller, `elimination/numeric.py:310`.*
- 0 < δ ≤ 10⁻⁵ (up to rounding), and the option `bits` is 90. *Caller: `elimination/numeric.py:108, 347-348, 28`.*
- All cards call this with the same arguments. *Caller: every card runs the same list of fronts. Tests that would show a difference: the exponents `:680, 964`, the signs `:859`.*
- n < 2³⁰. *Memory: the lower triangle of the complement and the factor need about 6d·n² bytes on all cards together, for n = 2³⁰ more than 6·10¹⁸.*
- N ≤ 2²⁰ (needed only by `pending_surplus`). *No line tests it; on this data it is so, see Open.*
- With several cards, the order of the joined rows: in the assignment with a repeated index of `FactorStore.gather_map` (`:384`) the last value stays. *Specification: `Audit/Common/Assumptions.md`, section 8, N14; source of NumPy 2.5.5. See that section.*
- A pass over the rows below the pivots has at most 65,536 rows on each card. For the trees of the blocks a later test gives it (`checks/clauses.py:906-913`). For the last system it is *taken for granted ([glue]: `Audit/Common/Assumptions.md`, section 8, N27 (f))*.
- No report to the fault word is lost. *By reading: `Audit/Common/Assumptions.md`, section 8, N27 (e).*

**Concludes.** Outputs: the pair (S, report) or an exception; the parts, which are freed; the arena; both fault words.

*If a pair is returned, and no report to the fault word was lost:*
1. The number `n_neg` of the report is the number m of signs −1, exactly. There are m vectors f_1, …, f_m and numbers g_i > 0 (i ∈ P) such that for every vector x

   x\*Mx + Σ_c |f_c\*x|² ≥ Σ_{i∈P} g_i·|x_i|² + x_R\* S x_R.

   Here S is the matrix of the returned stored form, on the unknowns R. For n = k the last term is missing and `None` is returned for S. In words: after m squares are added, M is positive on the pivots and not below S on the rest.
2. S is a stored form as assumed above: unknowns R in increasing order, losses finite and > 0, whole numbers of absolute value at most 2⁹⁴+2⁹³, and the hashed sum of its words. So it can be a part of a later front. Exponents, losses, `diag`, `rowmax` and the hashed sum are the same on all cards.
3. `sur` of the report is finite. It is the largest loss_i of `PackedFront.conclude` over all rows, also those in R. On the pivots each loss is < δ. The losses stored in S are a little larger, by the rounding to its grid. **For the rows in R nothing is said about δ.** The callers test `sur` < shift later (`assembly/final_system.py:599-604`, `count/tree_stage.py:314, 317`).
4. `mag` has one number for each sign −1. It is only information.
5. The parts are freed. Both fault words are 0.

*If `ArithmeticFault` or "card out of memory" is raised:* the whole card has been waited for, both words are 0, and all buffers that this call took from the arena are given back. The parts are unchanged, because they are freed only at `:1166-1168`, after the last test. What comes after that raises no `ArithmeticFault`. So `elimination/numeric.py:346-354` may call again with the same parts. "Card out of memory" is not caught there; the run stops.

*Every other exception* (a failed `require`, "host arena full") goes through without clearing. Nobody in `elimination/` catches it: no result.

The caller passes `bits`, `delta`, `margin_pivot`, `margin_rows` and the five sizes of `tile_sizes`, nothing else. So in the certified run `n_columns` = 0, `block` = 512, `max_neg` = 10⁹, the vector test is on and the parts are always freed. Other values of `n_columns` and `block` are not covered here.

**Computes.** *Exact object:* the inequality above. *Steps:* start a list of the buffers taken; build a `PackedFront`; call `run`.

**Why.** Conclusions 1 to 4 are those of `PackedFront.run`. The rest is read from the lines: `reset_flags` waits for the card before it clears (`elimination/stored_forms.py:94-97`).

**Used by.** `elimination/numeric.py:313`, only for k > 0 and n above the limit of the dense way (:310): always if there is more than one card, else for n > 30,000 (complex) or 42,000 (real), or a smaller limit from `elimination/block.py:152-155`.

**Open.**
- **[warning]** Number of parts; see `PackedFront.__init__`.

## `PackedFront.__init__` (lines 650-699)

**Assumes.**
- The assumptions of `eliminate_front_packed`.
- The sizes fit together: `block` divides w, w divides the columns of a pass, 256 divides w, and a pass over pivot rows has at least w rows. *Test `:669-671`; a failure gives no result.*
- Contract of `pending_surplus`: it returns numbers with pending_i ≥ (1+2⁻³¹)·p_i and pending_i > p_i, where p_i = Σ_t s_t,i·4^(e_t,i − e_i) is the exact sum of the losses in the scale of the front. *Section of `pending_surplus`: this holds if pending_i is finite and N ≤ 2²⁰. If it is not finite, the front is refused, see `PackedFront.diag_shift`.*

**Concludes.** Outputs: only fields of the new object, and the room for the first part of the factor.
1. e: n whole numbers, equal on all cards (*test `:680`*). Nothing else is claimed. They are a proposal of `provisional_exponents`.
2. `addends`: for each part the place of each of its unknowns in the front, and the exponents e_t,i − e_i. *Tests in `Addend.__init__`, `elimination/stored_forms.py:538, 542`.*
3. `pending`: as in the contract of `pending_surplus`, for this e.
4. All sums start at 0: `r` (losses), `q` (squares of row norms), `amax` (largest assembled entries), the hashed sums of the parts, the vectors y and z of the random test. The number of roundings starts at 1, the list of negative signs is empty.
5. The random vector v has entries ±1, or ±1 and ±i. No claim uses it.

Every branch: real and complex, one and several cards. The options `tile`, `panel_width`, `host_factor`, `host_schur` keep their default in the certified run. For another width the test above decides.

**Computes.** Nothing is rounded here except in `provisional_exponents` and `pending_surplus`.

**Why.** Direct from the lines.

**Used by.** `:636`.

**Open.**
- **[warning]** `pending_surplus` adds one number for each part, rounded to nearest, and pays for this with the factor SF. That is enough for 2²⁰ parts. The factor 1+2⁻³¹ is lost at about 2²² parts, and pending_i ≥ p_i at about 2²³. No line tests N (`LIMITS.md`, row 24). N is at most the number of leaves of the whole elimination (Open of `eliminate_fronts`, `elimination/numeric.md`). On this data these are at most 81 in the real stage of the last system, 89 in the complex stage and 44,716 in a block, so the certified run cannot reach it. What is missing is a test for other data.

## `PackedFront.diag_shift` (lines 723-735)

**Assumes.**
- (H, L) are high and low words of m rows, for the columns c0, c0+1, …; row a of the pair is row pos_a of the front, and the places pos_a are different. *Callers `:796`, `:1062`: pos is a part of the list of own rows.*
- The sign is −1. *Both callers.*
- Reading and writing single entries by lists of different places is exact and changes nothing else. *Specification: `Audit/Common/Assumptions.md`, section 8, N16.*

Nothing is assumed about the size or the sign of the amounts `val`.

**Concludes.** Output: the pair (H, L), changed in place. Let (h, l) be the real part of the entry in row and column i, and v = val_i. If i lies in the columns of the pair, then the new real part (h′, l′) satisfies, if both words are finite,

h′ + l′ ≤ h + l − v and |l′| ≤ u·|h′|.

All other entries, and the imaginary part, are unchanged. If v is not finite, or a sum overflows, then h′ or l′ is not finite. Such an entry is not lost: on a pivot it makes the sum of the residuals "not a number" or infinite, and `:1148` refuses; in R, `pack_rows` refuses it (`elimination/kernels/factor.cu:130`, bit 4). If no diagonal entry lies in the pair, nothing is done.

**Computes.** *Exact object:* h + l − v. *Steps:* RN(h−v) and its exact error b; then t = RD(l+b); then the exact sum of RN(h−v) and t is written as (h′, l′). So the only error is that of RD, and it goes down.

**Why.** RN(h−v) + b = h−v exactly, t ≤ l+b, and the last step is exact.

**Used by.** `:796` with v = RN(pending+δ), on pivot rows. `:1062` with v = pending, on rows in R.

**Open.** Nothing.

## `PackedFront.run` (lines 737-754)

**Assumes.**
- The object is new, as `__init__` leaves it. *Caller `:636`.*
- The contracts of `pivot_tiles`, `rows_of_x`, `schur_complement` and `conclude`.
- *Streams.* The kernels run on four streams: the main one and three side streams s1, s2, s3 (`:677`). s1 and s2 read rows of the factor back and test their check numbers. s3 adds up the parts for the next pass while the main stream works on the present one. All four are ordered by events. A kernel sets its bit in the fault word by one atomic operation. *Specification (CUDA): atomic operations lose no change among themselves.*
- No bit of the fault word is lost. *By reading:* while the side streams work, the main word is changed only by atomic operations of kernels. The reports that Python makes during this time (`arith/residue_product.py:390`, reached from `_Sweep.panel`; 172; 619-620) go to the second word, on the main stream (`Audit/Common/Assumptions.md`, section 8, N27 (e)). When the words are read is said below.

**A second argument for k ≤ w** (by hand). It does not use that no report is lost. Write a_i for the exponent `expo` of a part at place i minus the exponent e_i of the front. The kernel loads the entry (i, j) of this part with the exponent E = a_i + a_j − 92, and it reports E outside −700..600 (bit 4).
- *The upper limit 600.* By the lines `:547-556` a_i ≤ 222 at a pivot and ≤ 74 in R, for each part whose `rowmax` at i is above 0, if `margin_pivot` ≥ 1, as in the certified run. Then E ≤ 352 where both places have `rowmax` above 0. A wrong power of two does no harm at a stored 0. So only this is needed of a part: `rowmax` is a number above 0 at each place whose row or column has a stored whole number other than 0. A part from `PackedFront.conclude` has this property (conclusion 5 there). Parts from `_pack_form` and `form_from_pieces` have it by conclusion 7 of these sections (`elimination/stored_forms.md`). `relabel_form` only changes the order (its conclusion 3).
- *The lower limit, if k ≤ w.* The first pass of all is loaded before any `panel` runs, and it has the diagonal entries of all pivots. The diagonal entries of the rows in R are loaded once more in `schur_complement`, where the word is changed only by atomic operations; there a_i is not larger than before, since e_i has only grown. If E < −700 at (i, j), then a_i or a_j is below −304, so E < −700 also at (i, i) or at (j, j) of the same part. So one of these loads reports it, and this report is not lost.

So for k ≤ w the loss of a report of an exponent does no harm. The other report of a side stream, bit 16, is set only if a stored row has changed in memory.

**Concludes.** Outputs: the pair of `conclude`, or `ArithmeticFault`. If a pair is returned and no report was lost, then conclusions 1 to 4 of `eliminate_front_packed` hold, with these numbers:
- f_c is D⁻¹ times column c of F, for the columns c with sign −1.
- g_i = 4^(e_i)·(δ′_i − loss_i), with δ′_i = RN(pending_i + δ) − p_i. δ′_i is above the double just below δ, by the contract of `pending_surplus`. So g_i > 0, because loss_i < δ is tested. This is what the page of `elimination/numeric.py` uses (its conclusion 2).
- S has the exponents e_i of the rows in R.

Branches: for n = k there are no rows R; the steps for R are skipped and S is `None`. The test at `:745` compares with 10⁹ in the certified run; a failure is an exception and claims nothing. For more than one negative sign, `sg` has −1 at exactly these pivots.

*When is the word read?* At `:848`, `:969` and `:1147`. Before each of them the main stream has waited for the last load of s3 (`:608`, `:1060`, `:1102`) and for the last rows of s1 and s2 (`:502`), and all loads and requests have been used up. For more than one card the words of all cards are joined first (`elimination/stored_forms.py:136-141`). So no report comes too late.

**Computes.** *Exact object:* DMD = F J F\* + (0 on P, C on R×R) + error. *Steps:* pivot rows, then the scales of the rows in R, then these rows of F, then C, then the random test, then the sums.

**Why.** *The order of the calls.* `pivot_tiles`, then (only for n > k) `rows_of_x` and `schur_complement`, then `conclude`. Each has its assumptions from the conclusions of those before it. Between them only `sg` is made from the complete list of signs, and `row_scales` and `vector_check` make a proposal and a test. So conclusions 1 to 4 of `eliminate_front_packed` are conclusions 3 to 7 of `conclude`; the inequality is proved there in step 5.

*δ′_i is above the double s just below δ.* Write v = pending_i and p = p_i. It is finite, since otherwise loss_i is not (`diag_shift`). By `pending_surplus` v > 0 and v ≥ (1+2⁻³¹)p, so v − p ≥ 2⁻³²v. The test `:1148` needs δ > loss_i, and loss_i > 2⁻¹⁰⁴ (`conclude`, step 3), so δ is far above 2⁻¹⁰²². Hence s ≤ δ(1−u), and RN(v+δ) ≥ (1−u)(v+δ). Therefore
 δ′_i = RN(v+δ) − p ≥ (1−u)δ + (v − p) − uv ≥ s + (2⁻³² − u)v > s.
The test `:1148` gives loss_i < δ, both doubles, so loss_i ≤ s < δ′_i and g_i > 0. ∎

**Used by.** `:636`.

**Open.** Nothing.

## `PackedFront._passes_of_chunk` (lines 756-759)

For chunk number K = 0, 1, … of the pivots it returns the number of passes over the rows: count on each card the own pivot rows with place ≥ K·w, take the largest count, divide by the rows of a pass, and round up. *Caller `:774`: K·w < k, and the rows of a pass are > 0 by the test `:670`.* What the caller uses: the number is the same on all cards, since all know the owner of every unknown. It is ≥ 1. Together with `_pass_range` the passes of each card cover its own pivot rows from place K·w on, each exactly once; a card with fewer rows gets empty passes at the end. Whole numbers only. **Open.** Nothing.

## `PackedFront.pivot_tiles` (lines 761-848)

**Assumes.**
- The state of `__init__`. *Caller `:738`.*
- Contract of `_Prefetch._load`: it gives the own rows a, …, c−1 in the columns of the chunk, as pairs, with Σ_t 2^(…)·Z_t in the scale of the front, one rounded addition for each part, and it raises `amax` and the hashed sums. A bad exponent sets bit 4.
- Contract of `RowFeed._issue`: the rows read are the rows stored, or bit 16 is set.
- Contracts of `diag_shift`, `_share_tile`, `FactorStore.gather_map`, `TileElimination.negate_columns`, `TileElimination.eliminate`, `FactorStore.store`, and of `packed_residues`, `accumulate`, `reconstruct` in `elimination/stored_forms.py`.
- With several cards, the order of the joined rows: in the assignment with a repeated index of `FactorStore.gather_map` (`:384`) the last value stays. *Specification: `Audit/Common/Assumptions.md`, section 8, N14; source of NumPy 2.5.5. See that section.*
- The rows of a pass are at most 16,384 and at least w. *Caller: `tile_sizes` gives 16384, 8192 or 4096 (`elimination/numeric.py:88-93`); test `:670`.* So no list of exponents is too short here.
- `_pass_range`, `_passes_of_chunk`, `_tile_limits`.

**Concludes.** Outputs: the stored rows of the factor for the pivots; the list of negative signs with `mag`; the approximate inverses of the diagonal blocks; r, q, `amax`, `rounds`; the hashed sums; the vectors y, z; the array `spare_sums`, which nobody reads. The exponents e do not change for the pivots, neither here nor later.

Let A_ij be the exact entry of D(Σ_t S_t without losses)D and v_i = RN(pending_i + δ). If the call returns, no word had a bit, and (unless a bit was lost)
1. F is defined for all pivot rows, on the grid 2⁻⁹⁰, stored without error, with F_ij = 0 if the block of i comes before the block of j. Each row of F has Euclidean norm ≤ 1. This is for the whole row: q_i has the squares of row i from all chunks up to its own, for every own row. So the test at the end covers every row that was used in a product at `:814` or `:828-840`.
2. The signs are the same on all cards.
3. For all pivots i ≥ j there is a number E_ij, and there are v′_i ≥ v_i, with A_ij − [i=j]·v′_i = (F J F\*)_ij + E_ij.
4. E is a sum of two kinds. The first is the residual that was computed and added up: for each pivot i, the sum over the cards of r_i is an upper bound for the sum of |E_ij|₁ over the whole row i, up to a factor 1+u (only the high words are added) and the rounding to nearest when r is added up (`:841`). Here |·|₁ is |real part| + |imaginary part|. The second kind is the rounding of the matrix during the work: at most one for each part and at most `rounds` others in each entry. `conclude` pays for it.
5. `rounds` ≥ 1 + ρ, where ρ is the number that `eliminate` returned: at most ρ subtractions of each entry inside `eliminate`, and one at `:814`. For a tile of 16 blocks ρ = 5 and `rounds` = 6.

All branches: one card (the tile is copied) and several cards (it is gathered); cards without rows in a pass take part with empty arrays. A factor kept on the host is covered: `store` copies it.

**Computes.** *Exact object:* for each chunk K, the rows i ≥ K·w of A − diag(v) − (F J F\* from earlier chunks), then the factor of the chunk.
*Steps for each chunk and pass:*
- assemble the rows on s3 (N rounded additions); subtract v on the diagonal, downwards;
- for K > 0: subtract the product with all earlier chunks. It is formed exactly with residues and rounded once, when it is subtracted. Only entries on and below the diagonal are written (`lim`);
- first pass: collect the tile j0 ≤ i < j1 from all cards. These rows are the first own rows of each card, and they fit in the first pass since a pass has at least w rows. Every card factors the tile. Only card 0 puts its residuals into r (`:827`). Then `_share_tile` gives all cards the factor of card 0;
- other rows: `eliminate` below the tile. Row sums go to the row, column sums to the pivot of the column;
- store the rows of F.

At the end: q_i·SF ≤ 4⁹⁰ for all rows, else bit 4 (`:847`). For q_i "not a number" the comparison is false, so the bit is set. Then the words are read (`:848`).

**Why.** By induction over the chunks K = 0, 1, …; j0 = K·w and j1 are the ends of chunk K. For earlier chunks all own rows with place ≥ (their first column) are stored, and their signs are in the list.

*The passes.* The loop `:783-789` takes the passes in the order of the list `:776-781`, so `_Prefetch.next` returns the right one. They treat each own row with place ≥ j0 exactly once (`_passes_of_chunk`, `_pass_range`).

*One pass, before the factor.* For an own row i and a column j ≤ i of the chunk:
- `_Prefetch._load` gives the sum of the parts, with at most N rounded additions; everything above the diagonal is 0.
- `diag_shift` replaces the diagonal entry (h, l) by (h′, l′) with h′+l′ ≤ h+l−v_i. Let v′_i be the amount really taken off. So v′_i ≥ v_i, and no error is left to count.
- For K > 0 the feeds bring, for each earlier chunk q, the rows j0..j1 (from all cards) and the own rows of the pass, as they were stored (`RowFeed._issue`, 1), in the order in which the loop asks for them. `negate_columns` puts the signs on the first factor. `accumulate` adds up the products of all q, exactly, for j ≤ i (`_tile_limits`), and `reconstruct` subtracts the sum Σ_(m<j0) F_im s_m conj(F_jm) with one rounding. A card without rows in this pass takes the requests and does nothing with them. `reconstruct` needs the row norms ≤ 1; they are tested at `:847`, and if that test fails the call does not return.

*First pass: the tile.* Card g has some own rows with place in j0..j1. They are its first ones in the pass, and all of them are in this pass, because a pass has at least w rows. So the joined rows `where` are the rows j0, …, j1−1 in order (`gather_map`; for one card they are the first rows of Q). Every card gets the same tile. `eliminate` (first pass) is allowed: the tile is square, j0 is a multiple of `block`, and the list of signs is complete up to j0. After it `_share_tile` puts the factor and the squares of card 0 on all cards and shows that the signs are equal. The residuals of card 0 belong to exactly this factor, and only card 0 adds them to r (`:827`). `:833-834` copy the own rows of the tile and their squares back.

*The other rows* have places ≥ j1. `eliminate` (second pass) gets the same tile, now F, with the inverses that this card made; these need no property. Its row sums go to `rl` and from there to the places of the rows in r, its column sums to r at j0..j1, its squares to q.

*Conclusion 1.* `store` tests that the entries are on the grid and stores 0 above the blocks of the diagonal. q_i has got the squares of all blocks of row i, chunk by chunk, for every own row, each once. `:847` and `_flag_unless` give Σ_m |F_im|² ≤ 1 over the whole row; k/512 plus the number of chunks is below 2²¹ (k ≥ 2²⁸ would need more than 4·10¹⁷ bytes). The words of all cards are joined at `:848`, so this holds for all pivot rows.

*Conclusion 2* is `_share_tile`, chunk by chunk.

*Conclusion 3.* Take j ≤ i with j in chunk K. The subtraction at `:814` has the columns m < j0. By `eliminate`, conclusion 2, those inside have m from j0 to the end of the block of j. For larger m F_jm = 0. So together exactly (F J F\*)_ij was subtracted. Hence A_ij − [i=j]v′_i − (F J F\*)_ij is the last pair minus the errors of the additions and subtractions. This is E_ij.

*Conclusion 4.* `eliminate`, conclusion 3: r grows for row i by at least the sum of |W_ij|₁, W the high word of the last pair, and this pair has |·|₁ ≤ (1+u)|W_ij|₁. A place (i, j), i > j, counts once in row i and once in row j; inside the tile only card 0 counts it, outside only the card that owns row i. All these additions go upwards except the one at `:841`, at most one for each chunk and row. The other errors are the additions of the parts (at most N) and the subtractions.

*Conclusion 5.* One subtraction at `:814` and at most ρ inside, by the lines `:828, 838`. By the rule under `_Sweep.recurse`, a tile of t blocks gives ρ = 1, 2, 3, 4, 5 for t = 1, 2, 4, 8, 16. ∎

**Used by.** `:738`.

**Open.** Nothing.

## `PackedFront._share_tile` (lines 850-859)

For more than one card (*caller `:829-830`*) it overwrites the factor of the diagonal tile and the squares of its row norms, on every card, with those of card 0. *Specification: a broadcast copies the numbers without change, `Audit/Common/Assumptions.md`, section 8, N5 (documents of NCCL).* Then it compares the signs: each card makes a list of 0 and 1 for the pivots of the tile, and the lists must be equal on all cards, else `ArithmeticFault` (*test `:859`, `elimination/stored_forms.py:128-134`*). What the callers use, `pivot_tiles` and everything after it: all cards have the same factor, the same squares and the same signs of the tile. This is needed because the candidate for the factor may differ from card to card, and only the residual of card 0 is counted. The approximate inverses are not shared. They need no property, since the residual of every row is computed. `mag` may differ; it is only information. **Open.** Nothing.

## `PackedFront.rows_of_x` (lines 893-969)

**Assumes.**
- The conclusions of `pivot_tiles`. *Caller `:750`; `:848` has been passed.*
- n > k. *Caller `:748`.*
- The matrix W of `row_scales`, with 32 columns: any numbers. It only proposes scales.
- `margin_rows`: any whole number.
- A pass has at most 65,536 rows on each card. `residues_of` (`:938`) takes the first m entries of a list with 65,536 entries (`:148`, `:170`). For m above this the kernel would read behind the list. For the trees of the blocks a later test excludes it (`checks/clauses.py:906-913`). For the last system it is *taken for granted ([glue]: `Audit/Common/Assumptions.md`, section 8, N27 (f))*.
- Contracts of `_Prefetch._load`, `RowFeed._issue`, `FactorStore.gather_map`, `scale_pow2`, `packed_residues`, `unpack_rows`, `residues_of`, `negate_columns`, `accumulate`, `reconstruct`, `eliminate`, `store`, `pending_surplus`.
- With several cards, the order of the joined rows: in the assignment with a repeated index of `FactorStore.gather_map` (`:384`) the last value stays. *Specification: `Audit/Common/Assumptions.md`, section 8, N14; source of NumPy 2.5.5. See that section.*

**Concludes.** Outputs: the stored rows of the factor for R; the exponents e, raised for the rows in R; the exponents of the parts; `pending`; r, q, `amax`, `rounds`; the hashed sums; y, z; the empty array `X_neg`.
If the call returns, no word had a bit, and (unless a bit was lost)
1. e_i is unchanged on P. For i in R it is the old e_i plus a whole number ≥ 0. It is the same on all cards (*test `:964`*). From here on e is final.
2. `pending` is again an upper bound as in the contract of `pending_surplus`, for the final e. The exponents of the parts belong to the final e too.
3. For all i in R and all pivots j: A_ij = (F J F\*)_ij + E_ij, with A in the final scale, F on the grid 2⁻⁹⁰ and stored without error, each row of norm ≤ 1. The test at `:968` is for the whole row, all k columns, so it covers the rows used at `:938` and later at `:1049, 1054`.
4. E is as in `pivot_tiles`: the computed residuals are added to r_i for the row and to r_j for the pivot. The rounding is at most one for each part and `rounds` others in each entry, in the final scale.
5. `amax` for the rows in R is in the final scale and bounds what was assembled, up to 2⁻¹⁰⁷⁵ (`:926` is one rounded product with a power of two).

All branches: cards with no rows in a pass still take part in the exchange of rows. The branch `:953-956` for `n_columns` > 0 is not reached in the certified run.

**Computes.** *Exact object:* the rows F_R with F_R J F_P\* = A_RP, up to the residual. *Steps for each pass:*
- assemble the rows, columns 0, …, k−1, with the first e;
- for each row a scale: 2^(e2) near the size of the row of F times a margin, e2 ≥ 0, from the product with W. Multiply the row and its `amax` by 2^(−e2). This is exact, or a very small number is rounded with an error ≤ 2⁻¹⁰⁷⁵, or bit 4 is set (`arith/kernels/front_kernels.cuh:600-633`);
- for each chunk K: subtract the product with the earlier chunks (one rounding), read the tile, `eliminate`;
- store the rows.

Then: e = e + e2, new exponents of the parts, new `pending`, the test q_i·SF ≤ 4⁹⁰ (false for "not a number"), and the words are read (`:969`).

*Rows of a pass* (`:900-910`): the smallest of three numbers. (a) max(256, `pass_rows_x`), (b) max(256, `mem_rows_x`/(32dk)), (c) the own rows of the fullest card; all cut or raised to a multiple of 256. The passes cover all own rows in R.

**Why.** *The passes* treat each own row in R once: `rows` is made smaller at `:910` only as far as (number of passes)·`rows` ≥ the rows of the fullest card (`_pass_range`).

*One pass.* `_Prefetch._load` gives the rows with the first exponents, all columns j < k; here j < i always. Each addition has an error ≤ 3u²(1+4u)·(amax of the row) in |·|₁ (its conclusions 1 and 3).
- *The scale.* e2_i ≥ 0 is a whole number, whatever the proposal was (`:922-923`; `pow2_exponent` is finite also for "not a number"). `scale_pow2` multiplies the words by 2^(−e2_i), exactly or with a loss ≤ 2⁻¹⁰⁷⁵ in a word, or it reports. With e_i + e2_i as the new exponent, 2^(−e2_i)·A_ij is the entry of A in the final scale. The errors of the additions are multiplied by the same number, and so is `amax`, up to 2⁻¹⁰⁷⁵.
- *Chunk J, columns j0..j1.* The feed gives, in the order of the list `:918-919`, the rows j0..j1 of F in each earlier chunk q and last the tile. The columns of x in the chunks q < J hold F already. `residues_of` tests again that they are on the grid. So `reconstruct` subtracts Σ_(m<j0) F_im s_m conj(F_jm), rounded once, for all j of the chunk. It needs the row norms ≤ 1: for the rows j0..j1 by conclusion 1 of `pivot_tiles`, for row i by the test at `:968`.
- `unpack_rows` gives back the stored tile without rounding, with 0 above its blocks. `eliminate` (second pass) finds the inverses of the same blocks from `pivot_tiles` and leaves F in the columns j0..j1.

*Conclusions 1 and 2.* `:924` fills the places of the own rows, all others are 0. So the sum over the cards is exact (`Ranks.reduce_sum`, 1), and e grows by e2 on R and by 0 on P. The rest are the contracts of `require_equal`, `set_units` and `pending_surplus`.

*Conclusion 3.* As in `pivot_tiles`: at the place (i, j) the subtractions have the columns m < j0, then those from j0 to the end of the block of j, and F_jm = 0 beyond. `store` tests the grid; no column lies beyond its limit, because i ≥ k. q_i has got the squares of all blocks of the k columns, and `:968-969` test the sum on all cards.

*Conclusion 4.* `eliminate`, conclusion 3, for each chunk: the row sums are collected upwards in `rl` and added to r_i with one rounding (`:951`), the column sums go upwards to r_j. The count of the subtractions is that of `:947`.

*Conclusion 5* is conclusion 3 of `_Prefetch._load` with the scaling above. Rows with a loss that is not finite, or entries that are not finite, are refused at `:1148`. ∎

**Used by.** `:750`.

**Open.** Nothing.

## `PackedFront.schur_complement` (lines 971-1104)

**Assumes.**
- The conclusions of `rows_of_x`. *Caller `:751`; `:969` has been passed.*
- Contracts of `diag_shift`, `Addend.add_into`, `RowFeed._issue`, `FactorStore.gather_map`, `packed_residues`, `negate_columns`, `accumulate`, `reconstruct`, `pack_rows`.
- With several cards, the order of the joined rows: in the assignment with a repeated index of `FactorStore.gather_map` (`:384`) the last value stays. *Specification: `Audit/Common/Assumptions.md`, section 8, N14; source of NumPy 2.5.5. See that section.*
- The sizes `pass_rows_schur` > 0 and `pass_cols_schur`, a multiple of w. *Test `:669` for the columns; caller: `elimination/numeric.py:73-96` gives a multiple of 128 rows, at least 128 (2048 is only the point where it stops making the number smaller), and at least w columns.* No list of 65,536 exponents is used here.
- *Streams.* Parts are added up on s3, copies to the host run on s3, everything else on the main stream; s1 and s2 read rows. s3 starts after the main stream has finished `rows_of_x` (`:1013`). On the main stream no step here reads, changes and writes back the fault word. So no report made here can be lost.

**Concludes.** Outputs: a new stored form S on R, still without losses; `rowmax`, `diag_s`; the hashed sum; `amax`, raised; the hashed sums of the parts; y. The factor is only read.
If no word has a bit at `:1147`, then
1. For all i ≥ j in R there are Z_ij and v′_i ≥ pending_i with 2⁻⁹²·Z_ij = A_ij − [i=j]·v′_i − (F J F\*)_ij + E_ij, with A in the final scale. E_ij has one rounding for each part, one for the subtraction of the product (all chunks together), and the rounding to the grid 2⁻⁹², at most one unit for each real part.
2. |Z_ij| ≤ 2⁹⁴ + 2⁹³ for each real part. An entry that is larger, infinite or not a number sets bit 4 (*test `elimination/kernels/factor.cu:130`*).
3. Every word of S that belongs to an entry on or below the diagonal is written exactly once. The others are 0. The hashed sum is that of these words, by the same rule by which a later front adds it up.
4. If the diagonals of all parts are real, so is the diagonal of S: the diagonal of F J F\* is an exact sum of real numbers, and `:1062` changes only the real part.
5. `rowmax` and `diag_s` are for later scales only (`rowmax` of row i is the largest modulus of a real part or imaginary part of a high word in row i or column i of this card). The one property that is needed stands in conclusion 5 of `PackedFront.conclude`.

All copies to the host are finished when the main stream goes on after `:1102`, up to the wait at `:1164`.

Branches: panels on the card and on the host; cards without rows in a pass.

**Computes.** *Exact object:* C = A_RR − diag(pending) − F_R J F_R\* on and below the diagonal. *Steps for each pass (some columns, some own rows):* set the block to 0; add the parts on s3; form the product with all chunks in residues, without rounding; subtract `pending` on the diagonal, downwards; subtract the product, rounded once, for j ≤ i; round to the grid and store.

**Why.** *The passes cover the triangle once.* The column ranges q0..q1 are disjoint, cover 0..n−k and end at edges of panels (`:987`, all multiples of `wp` or n−k). For each range the passes cover the own rows with place ≥ k + q0, each once (`:984-989`, as in `rows_of_x`). So each place i ≥ j in R comes once, on the card that owns row i.

*The order of the work.* s3 clears the block and adds the parts only after the main stream has packed the last pass (`:1034`), and the main stream uses the block only after that (`:1060`). A copy to the host reads `out`. The last flush of each pass empties the list of copies (`:1046`, `:1019` with fraction 1), and the main stream waits for it (`:1074`) before it writes to `out` again (`:1093`). After the loop the rest is copied, and the main stream waits (`:1098-1102`).

*One pass.* The parts carry the final exponents (`rows_of_x`, 2). `Addend.add_into` adds each entry j ≤ i once, at most N additions, and leaves 0 above the diagonal.
- For each chunk q of pivots the feeds give the own rows of the pass and the rows of the columns, in the order of the lists `:1003-1005`. The step `cols` is a multiple of 256, as `accumulate` asks. After all chunks the residues stand for Σ_(m<k) F_im s_m conj(F_jm), exactly, for each j ≤ i (`:1028, 1030, 1057`). Here no F_jm is left out, so this is (F J F\*)_ij.
- `diag_shift` takes `pending`_i off, downwards. Let v′_i ≥ `pending`_i be the amount really taken off.
- `reconstruct` subtracts the product with one rounding, for j ≤ i. All row norms are ≤ 1 by `:848` and `:969`, which have passed.
- `pack_rows`, panel by panel: the first row r0 is the first own row of the pass with place ≥ (first column of the panel), and the limit of row i is i − (first column) + 1. So exactly the entries j ≤ i of this panel are stored, at the row's own place in the panel.

*Conclusion 1.* Collect the errors: the additions, one subtraction, and |2⁻⁹²Z_ij − (h+l)_ij| ≤ 2⁻⁹² in each part (`pack_rows`, 1).
*Conclusion 2* is `pack_rows`, conclusion 2 with its two bounds added.
*Conclusion 3.* Each place comes once, as shown; the other words of a row are 0 (`pack_rows`, 3). The hashes are odd numbers made from the names of the unknowns, with the constants 1 for rows and 2 for columns (`:1007-1008`). A later front uses the same (`:682-683`; `elimination/numeric.py:237-238`).
*Conclusion 4.* If all parts have the number 0 as imaginary part at (i, i), the pair there stays (0, 0): sums of zeros are 0, `diag_shift` changes only the real part, the imaginary part of Σ s_m|F_im|² is 0. Both imaginary words of the old pair are 0, so the kernel `reconstruct` leaves (0, 0) (its conclusion 3, `Audit/elimination/kernels/factor.md`).
*Conclusion 5.* Nothing is claimed here. ∎

**Used by.** `:751`.

The fault word is not read in this function but at `:1147`.

**Open.** Nothing.

## `PackedFront.conclude` (lines 1130-1175)

**Assumes.**
- The conclusions of `pivot_tiles`, and for n > k those of `rows_of_x` and `schur_complement`. *Caller `:754`.*
- y holds the result of `vector_check`: any numbers. The random test can only refuse.
- r has been added up with at most 2²⁰ roundings to nearest in each entry. All other additions go upwards. *Count: for each row one for each chunk of pivots (`:841`), one in `rows_of_x` (`:951`), and G−1 for the sum over the cards. A chunk has at least 4096 columns, except the last, and n < 2³⁰; so these are about 2¹⁸ at most.*
- The sum over cards adds in some order, rounded to nearest, with the same bits on all cards; for whole numbers it is exact modulo 2⁶⁴. *Specification: `Audit/Common/Assumptions.md`, section 5 and section 8, N5; section of `Ranks.reduce_sum`.*

**Concludes.** Outputs: the pair (S, report); the losses, exponents, hashed sum, `diag` and `rowmax` of S; the factor and the parts, freed; bit 4 of the second word.
If the call returns, then
1. Every stored entry of every part was read exactly once for the matrix. *By the cut into passes, see Why.* For each part the hashed sum of the words read is that of the words written. *Test `:1145`.* That the words are unchanged is the standing assumption on the memory. The test is evidence for it, not proof: two different contents could have the same 64 bits.
2. All assembled entries were at most 8d in the scale of the front, and every row of F, over all k columns, has norm ≤ 1. *Test `:1134-1135`; false for "not a number".* These are all rows that `reconstruct` used at `:814`, `:943` and `:1064`: pivot rows and rows in R, each tested on the card that owns it, and the words of all cards are joined at `:1147`. The same sums were tested before, at `:847` for the pivot rows and at `:968` for the rows in R. So |N| ≤ 4⁹⁰ holds in each of the three calls, by Cauchy and Schwarz.
3. No word had a bit when it was read, on any card. *Test `:1147`.*
4. Put loss_i = sur_i of the report's rows. For every i, loss_i is finite and at least Σ_j |E_ij|₁, where E is the whole error in row i, taken over pivots and R (on the diagonal the real part), but without the rounding to the grid of S, which item 5 adds. That is: A − diag(v′) = F J F\* + (0 on P, C on R×R) + E, with A as in `pivot_tiles`, in the final scale. The rounding of `reconstruct` is contained: an entry has at most N additions of parts, one `reconstruct` (`:814`, `:943` or `:1064`) and ρ subtractions inside `eliminate` (none in R×R). Together this is at most N + `rounds`, and `:1137` counts one more. (The shift on the diagonal, `:796` and `:1062`, is rounded downwards; this rounding is contained in v′.) For i in P: loss_i < δ. *Test `:1148`; "not a number" fails both parts of it.*
5. For n > k: S has the exponents e_i, the losses RN(RN(loss_i + (n−k)·d·2⁻⁹²)·SF), finite and > 0, and the right hashed sum. So S is a complete stored form. (`:1148` tests loss_i, not the stored number, which is a little larger. It is finite because loss_i is small on R: by item 2 the entries of these rows are at most 8d, and each product subtracted is at most 1 in absolute value.)
   - Exponents, losses, `diag`, `rowmax` and the hashed sum are the same on all cards. *Exponents: test `:964`. The others come from sums and maxima over all cards (`:1136, 1158, 1159, 1162`) and from numbers that every card has. `rounds` is such a number: every card factors the tile of every chunk, and ρ depends only on its width.*
   - `rowmax` is finite, and it is above 0 at each place whose row or column in S has a stored whole number other than 0. *It is made from the largest high word of the row and of the column (`:1067-1071`), joined over the cards. Above the diagonal the block is 0. An infinite entry or "not a number" on or below it is reported by `pack_rows`. A high word is not 0 where the stored number is not 0, because |l| ≤ u|h|.*
6. Together: the inequality of `eliminate_front_packed`, conclusion 1.
7. `sur` is the largest loss over all n rows. `n_neg` is the number of signs −1.

**Computes.** *Exact object:* the row sums of |E|. *Steps:*
- T = `rounds` + N + 1, the largest number of roundings in one entry;
- a = 2⁻¹⁰⁴·T·10d·n, the share of the rounding. For each rounding and entry it allows 40d·u², since 2⁻¹⁰⁴ = 4u²;
- loss_i = RN(RN(RN(r_i·(1+2⁻⁵¹)) + a)·SF).

The factor SF pays for the roundings of these lines and for those in the sum r.

**Why.** N is the number of parts, T = `rounds` + N + 1.

*Step 1, conclusions 1, 2, 3 and 7.* The rectangles that were loaded are: own rows with place ≥ j0 and the columns j0..j1, for each chunk (`pivot_tiles`); own rows in R and the columns 0..k (`rows_of_x`); the rectangles of `schur_complement`. Together they contain each place i ≥ j once, on the card that owns row i. So each stored entry is read once. The rest are the tests at `:1134-1135`, `:1145`, `:1147` and `_flag_unless`. `amax` has the larger value of all three loads (`:1103`).

*Step 2, the errors at one place i ≥ j.* All row norms are ≤ 1 (conclusion 2), so the sums of the Z are at most 1, see "Three lemmas". `rounds` is far below 2²², because a chunk has at most 16 blocks. By `:1148` every loss is finite, so r is finite, and so is each last high word that was added into it; on R×R `pack_rows` has tested the words. So the pairs before are finite too.
- *An addition of a part* costs at most 3u²(1+4u)·(8d + 2⁻¹⁰⁷⁵) < 25d·u² in |·|₁, by the test of `amax`. For i in R, j in P this is in the final scale (`rows_of_x`, 5). There are at most N.
- *A subtraction, i ≠ j.* After the last addition the pair has |h+l|₁ ≤ (1+u)·8d + 25d·u² + 2⁻¹⁰⁷⁰, so |h|₁ + |l|₁ ≤ 8d(1+2⁻⁵⁰), also after the scaling at `:925`. Lemma 1 with K ≤ 8d(1+2⁻⁵⁰) + √d gives at most 1.21K·u² < 11d·u² (10.9u² for d = 1, 21.1u² for d = 2).
- *A subtraction, i = j.* The shift v′_i has no limit of its own, so Lemma 2 is used. The pair after the shift has |l| ≤ u|h| (`diag_shift`). In P the last pair is at most (1+u)|W_ii| ≤ (1+u)·loss_i < 2, because |W_ii| ≤ r_i ≤ loss_i < δ. In R it is the pair that is packed: |h| ≤ 4 (`pack_rows`, 2) and |l| ≤ u|h| ≤ 2⁻⁵¹. So the cost is at most 7.3u².
- There are at most `rounds` subtractions (`pivot_tiles`, 5; `rows_of_x`, 4; one in R×R).
- The scaling at `:925` costs at most 2d·2⁻¹⁰⁷⁵ ≤ 2⁻¹⁰⁷³.

*Step 3, the row sum.* Let r\*_i be the exact sum of |W_ij|₁ over the row i of the Hermitian matrix, over all places with a column or a row in P. By conclusion 4 of `pivot_tiles` and of `rows_of_x`,
 Σ_j |E_ij|₁ ≤ (1+u)·r\*_i + n·d·u²·(25N + 11·`rounds`) + n·2⁻¹⁰⁷³.
*What is held.* Let r_i be the sum over the cards. It has at most 2²⁰ roundings to nearest, all other additions go upwards, so r_i ≥ (1 − 2²⁰u)·r\*_i = (1 − 2⁻³³)·r\*_i. RN(r_i(1+2⁻⁵¹)) ≥ r_i, because r_i is a double. The number a = 2⁻¹⁰⁴·T·10d·n = 40u²·d·n·T is formed with at most 4 roundings. Sums lose nothing near 0, and the product with SF is above 2⁻¹⁰⁴. So
 loss_i ≥ (1−u)²·SF·((1−2⁻³³)·r\*_i + (1−u)⁴·a) ≥ (1+2⁻³¹)(r\*_i + a),
since (1−2⁻³³)(1−u)²(1+2⁻³⁰) and (1−u)⁶(1+2⁻³⁰) are both above 1+2⁻³¹. And a = 40u²dn(N + `rounds` + 1), so
 loss_i − Σ_j |E_ij|₁ ≥ 40u²dn − n·2⁻¹⁰⁷³ > 0.
This is conclusion 4. Very small lost numbers arise only at `:925-926` and are paid by this spare part; those in `pending_surplus` are paid there.

*Step 4, conclusion 5.* (n−k)·d·2⁻⁹² is exact, and (1−u)²·SF > 1, so the stored loss s_i is at least loss_i + (n−k)·d·2⁻⁹² > 0. It is finite: for i in R every |W_ij|₁ is at most 8d + √d + 1 < 19, so r\*_i < 19·2³⁰, and with all roundings loss_i < 2⁴⁰. `rowmax`: let the stored number at (i, j) be not 0. Then its pair is not (0, 0), and |l| ≤ u|h| gives h ≠ 0. So `rowmax` is above 0 at i and at j, on the card of row i and after the maximum over the cards. It is at most 4, because every high word on or below the diagonal is, and above it is 0. The two factors at `:1163` and the added 2⁻⁹² keep it finite and above 0. (That the maximum of a row is found by `vector_norm`: *specification*, `Audit/Common/Assumptions.md`, section 8, L5; a small relative error does no harm.) `diag` at i is filled by one card only, so its sum is exact.

*Step 5, conclusion 6.* Use Lemma 3. DMD = A − diag(p), p_i the exact losses of the parts. By conclusion 4, DMD = F J F\* + (0 on P, C on R×R) + diag(v′_i − p_i) + E, where C has the pairs that were packed. On P v′_i ≥ RN(pending_i + δ) = p_i + δ′_i, on R v′_i ≥ pending_i ≥ p_i. So
 x\*Mx + Σ_c |f_c\*x|² ≥ Σ_(i∈P) (δ′_i − loss_i)·4^(e_i)|x_i|² + y_R\*(C − diag(loss))y_R.
C differs from 2⁻⁹²Z by at most d·2⁻⁹² in |·|₁ at each place, so by the last step of the proof of Lemma 3 y_R\*C y_R ≥ y_R\*(2⁻⁹²Z)y_R − (n−k)·d·2⁻⁹²·|y_R|². With s_i from step 4 the last term is at least y_R\*(2⁻⁹²Z − diag(s))y_R = x_R\* S x_R. That δ′_i − loss_i > 0 stands under `PackedFront.run`. ∎

*What the Lean theorems ask for here* (`Audit/elimination/factor.lean`).
- `PackedFront.conclude.contract` asks δ ≥ 2⁻¹⁰⁰⁰. No line tests this. It follows from the test at `:1148`. There is at least one pivot (k > 0, *test `:670`*). Its loss is above 2⁻¹⁰¹, since it contains the share a ≥ 40u² of the rounding, and it is below δ. `PackedFront.conclude_packed` proves this. It assumes that δ is finite and δ ≤ 1 (`elimination/numeric.py:108`).
- The bound loss_i < 2⁴⁰ of step 4 needs that the held sums r are also not much larger than the exact sums. The section of `eliminate` states only that they are not smaller. `Audit/Common/AbsSumsUpper.lean` proves the other side from the operations of `abs_sums_kernel`: a held sum is at most (1 + 2⁻⁵²)^a times the exact sum, where a bounds the number of additions on the longest path. There is no added constant, because these calls give no weights. That Lean file takes what the wrapper `arith/front.py:34-46` hands to the kernel as `KernelSame` and `KernelRect`; `Audit/Common/SweepLinkAbs.lean` proves both for a model of the wrapper that is written there. On the rows of R (at most 2¹⁸ chunks and 2²⁰ cards) a is at most 2⁵², so r_i ≤ 2⁴⁰ when the exact sum is at most 19·k and k < 2³⁰ (`R_row_le`). `R_row_le` takes the step of each chunk as a hypothesis, of the form that `rest_rows_up` proves. That the exact sum is at most 19·k is not proved in that file. `factor.lean` takes the upper bound as a part of `Callees` (`Up`); the files `Audit/Common/SweepLink*.lean` prove it there for the model of the sweep. For the model of the whole run in the old proof the bound is proved, with ≤: on R, 0 ≤ sur ≤ 2⁴⁰ (`elimination.packed_stored.sur_bounds`, `Audit/Common/PackedStored.lean`), from `elimination.packed_run.RunCore` and the field `no_underflow`. There the residuals of a row of R are at most 40 and the sum r is at most 20480·k.
- *What `factor.lean` takes for one own row and one chunk* is the structure `Callees`: the fields `sub`, `rho`, `subtracted`, `finite`, `inRest`, `sums`, `tileSq`, `restSq`, `columns` and `ends`. `sums` asks that the new r holds the old sum, |W.hi|₁ of the row, and the amount `inT`. This is the column of the row in the tile below the diagonal: in the first pass the row sums and the column sums of the tile go into the same vector (`:266, 279-280, 293`), so a tile row gets both. Below the tile `inT` is 0 (`inRest`). The running sum of a row below the tile is new for every chunk in `pivot_tiles.contract` (`:837-841`). In `rows_of_x.contract` one sum goes through all chunks and is added to r with one rounding (`:928-951`), as in step *Conclusion 4* of `rows_of_x`.
- *What the files `Audit/Common/SweepLink*.lean` prove* for the model of the sweep (`_Sweep.recurse`): all these fields but `sub`. `restChunk_callees` is for rows of R and for own rows below the tile. `tileChunk_callees` is for every row of a tile; its `columns` comes from the passes below the tile on one card (`cols_callees`).
- *Proved by hand on this page and the pages of the called functions, not in Lean:*
  - The field `sub`: the subtraction of the earlier chunks (`:809-814`, and `:943` in `rows_of_x`), by `accumulate` and `reconstruct`. `elimination.packed_front.callees_sub` (`Audit/Common/PackedFront.lean`) gives the field from the calls of `reconstruct` and the row norms. `Audit/Common/GapSubPacked.lean` (`packed_sub`, `packed_schur_sub`) gives the same from what `accumulate` and `reconstruct` leave in one entry, and `Audit/Common/GapSubChunk.lean` puts it into the models of the sweep (`rest_chunk`, `tile_chunk`). Which rows and columns are handed to `accumulate`, and that their integers are the factor on the grid, stays a hypothesis there, read off the program.
  - One factor F and one σ for all rows and chunks of a front (conclusions 1 and 2 of `pivot_tiles`). A `Callees` of the `SweepLink*` files speaks of one row and one chunk.
  - That every run of the passes below the tile is one of the runs that `cols` keeps in the `SweepLink*` files (it keeps a run if the column of the row sums to the amount given for the pass).
  - The column sums that `rows_of_x` adds into r of the pivot rows (line 948, `self.r[j0:j1]`): no theorem of `factor.lean` has them. They are additions upwards after the last rounding to nearest of that r on its card, so they have the form of `cols` of the chunk in which the row is a tile row.
  - The sums over several cards: of the column sums of the passes below the tile, and of r (line 1136). The chain of r in Lean is that of one card; for a tile row, `elim` stands for the call of card 0 (`:827-830`).
  - `crt_tile`, and `to_integers` with `residues_of`, are hypotheses there (`SubParts`, `Quantised`). `Audit/Common/GapSubChunk.lean` gives them: `sub` is what one entry of a `crt_tile` run without report leaves (`crtSub`, from `crt_tile.contract`), `quant` a quantising `to_integers` run without report (`quantRun`, from `to_integers.contract`). That the program's calls hand over these slices is read off the program; `GapSubEntry.lean` states what the calls of `update`, `diagonal` and `panel` then give. For a real matrix `crtSub` has results only for a real number: a run of the model that subtracts a number that is not real has no result. So whoever uses these theorems for a real run must show that the factor of the tile is real there; `rest_chunk` and `tile_chunk` do not say this.
- *From the calls to the front, in Lean* (`Audit/Common/PackedFacts.lean`, `elimination.packed_calls`). `packed_facts`: the calls of `pivot_tiles` for each pivot row, of `rows_of_x` for each row of R and of `schur_complement` for each place of R×R, with one F and one σ, give what `Audit/elimination/numeric.lean` asks of a packed front (`PackedFacts`), if the tests `:1134-1135` and `:1148` pass. `packed_turn`: so they give `PackedTurn`, the inequality that `eliminate_fronts.contract` takes for such a front; if `conclude` stops the run there is nothing to show. This is steps 2 and 3 above and the part of step 4 on R, without the model `PackedInput`. The proof puts the rows together: the place (i, j), j ≤ i, has the last pair of row i if j < k, else that of `schur_complement`; the row sum of the Hermitian matrix is the row i up to the diagonal and the column i below it.
- *What `packed_facts` still takes from the program* (the fields of `FrontRun`), **by hand**. There is no example in Lean that all these fields hold together; the three contracts have one each.
  - *Sizes and data:* k > 0, n < 2³⁰, δ ≤ 1, at most 2²⁰ parts, at most 2²¹ roundings; real numbers in a real run (`:654, 663`); real diagonals of the parts. Suppliers as under Assumes and in `pivot_tiles`.
  - *Which rows and columns.* Each own pivot row with place ≥ J·w is in exactly one pass of chunk J (`_passes_of_chunk`, `_pass_range`), each row of R in exactly one pass (`:900-911`), each place of R×R on or below the diagonal in exactly one rectangle (`:983-990`). Each place has one owner. So each row i has one sequence of chunks: J = 0, …, ⌊i/w⌋ for a pivot row, all J for a row of R, in this order; their columns are J·w, …, min(k, (J+1)·w) − 1, for the last chunk of a pivot row only up to i. Put in order this is 0, …, i or 0, …, k−1 (fields `cover`, `columns`, `diag`).
  - *One F and one σ.* `store` writes the rows of the pass on the grid 2⁻⁹⁰, exactly (`pack_rows` with need of exactness), and leaves out only numbers behind the block of the row, which count as 0 (`behind`, `blocks`). Nothing writes there again before `release`. So each later reader has the same F. The signs of a chunk are final when its tile is done: `diagonal` adds numbers ≥ j0 only (`:252`), and `:859` compares the cards (`callees`, `signs`).
  - *The loads* (`load`, `load2`, `amax_nn`, `amax_max`, `imag`): `_Prefetch._load` and `:1037-1038` start at 0 and add each part at most once per place; the error and the size of one addition are in `extend_add`, and `amax` keeps the largest; `:1103` takes the larger of both loads.
  - *The column sums* (`column_sum`). Take a pivot i in chunk J. The rows j > i of its column are: those of the tile, i < j < (J+1)·w; the other pivot rows; the rows of R. The first go into r with the row sums of the tile (`inT`). The second are the rows of the passes below the tile; each is in one pass, and `:838-840` adds its column sums into r (`colT`). The third are added at `:948`, chunk J, each row in one pass (`colX`). These sets are disjoint and are all j with i < j < n.
  - *The sum over the cards* (`gather`). For one card r at the end is the r of `pivot_tiles` plus the additions upwards of `:948`; for a row of R nothing is added later. For G cards let r^g be the sum on card g and S^g the exact sum of what went into it. The S^g add up to the sum S of one card, since the tile is counted on card 0 only (`:827`) and every other row has one owner. If r^g ≥ (1−u)^(n_g)·S^g and r^g ≤ (1+2⁻⁵²)^(a_g)·S^g, then G−1 more additions to nearest give r ≥ (1−u)^(max n_g + G−1)·S and r ≤ (1+2⁻⁵²)^(max a_g + G−1)·S, because all numbers are ≥ 0. This is what the field asks, for the exact sum S of the row only, with `late` ≥ max n_g + G−1 and `lateUp` ≥ max a_g + G−1. It is not asked for other S: for G > 1 the r of `pivot_tiles` in the model is the sum that one card would hold, not a number of the program, and it is compared with r only through S. That sum is finite: for a pivot the test `:1148` gives r_i ≤ loss_i < δ ≤ 1, so S < 2, and with a ≤ 2⁵² additions upwards each partial sum is below 2·e; a row of R has all its summands on one card, so there it is r_i itself.

**Used by.** `:754`.

**Open.** Nothing.

## `eliminate_front_dense` (lines 1178-1301)

**Assumes.**
- (`mat_hi`, `mat_lo`) is a square pair of order n, both with the same layout and no gaps in a row, and 0 < k ≤ min(n, 65536). *Test `:1189-1190`.* Only the entries on and below the diagonal are used.
- For a complex pair the diagonal is real. *Test `:1191-1193`; "not a number" there is refused, too.*
- The option `assembly_term` = (a, N): a_i ≥ 0 are numbers for the rows, N is a whole number ≥ 0. They describe the error of the pair, see Concludes. *Caller `elimination/numeric.py:318, 324`. That these numbers bound the error is conclusion 1 of `eliminate_fronts.assemble`: there is a Hermitian A′, not above the exact sum of the parts, with |A′_ij − (h+l)_ij|₁ ≤ 2⁻¹⁰⁴·N·a_i for i ≥ j. This is a little more than is used here, with M = A′.*
- 0 < δ ≤ 10⁻⁵ (up to rounding), `bits` = 90, `n_add` = 0, `restore_units` off. *Caller `elimination/numeric.py:28, 108, 322-324, 348`.*
- Contracts of `TileElimination.eliminate`, `_dense_schur`, `scale_pow2`, `add_to_diagonal`, `abs_sums`, `_flag_unless`.
- *Streams.* All kernels of this function run on the one current stream, in order. The reading threads of `elimination/block.py:269-305` have their own streams, but there they only copy leaves and unfold triangles (:42-73); no kernel there writes the fault word. So no report can be lost here.

Step 4 of Why uses n < 2²² and N < 2⁵³: n ≤ 42,000 (*caller:* `elimination/numeric.py:110-113, 310`; the trees of the blocks pass a limit that is not larger, `elimination/block.py:152-155, 228`), and N counts parts that lie in memory. Nothing is assumed about the scales: exponents that are too far apart set bit 4 in `scale_pow2`.

**Concludes.** Outputs: the report; the pair, overwritten; both fault words.
Let M be any Hermitian matrix with |M_ij − (h+l)_ij|₁ ≤ 2⁻¹⁰⁴·N·(a_i + a_j) for i ≥ j, where h+l is the pair at the start. If the call returns, then with e = `expo`, D = diag(2^(−e_i)), loss = `sur`:
1. `n_neg` = m is the number of signs −1, and `neg` is the increasing list of their pivots. With f_c = D⁻¹·(column c of F) for these pivots, for every x

   x\*Mx + Σ_c |f_c\*x|² ≥ Σ_{i∈P} 4^(e_i)·(δ − loss_i)·|x_i|² + y\* C′ y, with y_i = 2^(e_i)·x_i for i in R.

   This needs that all words of C′ on and below the diagonal are finite; no line of this function tests it. *Later test: `elimination/kernels/factor.cu:130`, when the caller packs C′ (`elimination/numeric.py:339`; `_pack_form`, conclusion 3).*

2. loss_i is finite for all i, and loss_i < δ on the pivots. *Test `:1292`; "not a number" fails.*
3. The pair now holds, in the columns 0, …, k−1, the factor F (rows on the grid 2⁻⁹⁰, each of norm ≤ 1; above the blocks of the diagonal old numbers stay, which count as 0), and on and below the diagonal of R×R the matrix C′. **C′ is in the scale of the front, and the losses are already taken off.** The diagonal of C′ is real (it is real at the start, the diagonal of F J F\* is an exact sum of real numbers, and the losses are real). On and below the diagonal of R×R each part has |l| ≤ u|h| if its words are finite: each entry has had at least one subtraction there, and the losses are taken off by `add_to_diagonal`, which gives this too. `_pack_form` uses both at `elimination/numeric.py:339`. Above the diagonal of R×R every entry is 0 if it was 0 at the start: scaling keeps a 0, and no other step writes there (`_dense_schur`, conclusion 2). *The pair of `eliminate_fronts.assemble` is 0 there, its conclusion 3.* So `rowmax`, which `_pack_form` makes from the whole square at `elimination/numeric.py:339`, sees no foreign numbers. In the pivot rows right of k nothing is claimed.
4. `expo` has e for all rows, relative to the scale of the pair that came in. The caller adds its own exponents (`elimination/numeric.py:326`).
5. If `keep_F_neg` is set: `F_neg` is a copy of the columns of F with sign −1, with 0 above their block. It is set when fronts are written out as samples. No line of the program reads it by name.
6. `mag`, `rounds`, `growth`, `resid1`, `vector_test`, `expo2` are information.

If a failure is raised, the pair is destroyed. The caller builds it again from the parts before each attempt (`elimination/numeric.py:318`), and the parts are freed only after success (:343-344). The word that was found not 0 is cleared at `arith/residue_product.py:256`, and the caller clears both (:354).

Branches: n = k (nothing for R; `expo2` is `None`). Real and complex. `columns` given: the exponents of these columns are not below 0; this changes no claim. The branch without `assembly_term`, `n_add` ≠ 0 and `restore_units` on are not used by the certified run and are not covered.

*What the Lean theorem gives* (`Audit/elimination/factor.lean`, `eliminate_front_dense.contract`). Conclusions 1, 2 and 3 on R×R, with F as an output of its own and the signs as yes or no for each column; so m is the number of yes. It says nothing about the columns 0, …, k−1 of the pair, nor conclusions 5 and 6.

**Computes.** *Exact object:* DMD = F J F\* + (0 on P, C on R×R) + diag(δ on P) + error. *Steps:*
- e_i from the diagonal, plus `margin_pivot` on P, ≥ 0 on R. Scale the pair: exact, or an error ≤ 2⁻¹⁰⁷⁵, or bit 4;
- subtract δ on the diagonal of P, downwards;
- r0 = sums of the absolute values of the entries of each row, upwards;
- `eliminate` on P×P; signs;
- scales e2 ≥ 0 for the rows in R from a random estimate; scale these rows and columns; e = e + e2 on R;
- `eliminate` on the rows of R, 32,768 at a time; then C by `_dense_schur`;
- the test q_i·SF ≤ 4⁹⁰, else bit 4;
- with T = the largest number of roundings of one entry, ϑ = 2⁻¹⁰⁴·T, and w_i = 2^(−e_i):
  loss = RN of { r·(1+2⁻⁵¹) + ϑ·(r0 + (T+1)·n) + 2⁻¹⁰⁴·N·w_i·(a_i·Σ_j w_j + Σ_j a_j·w_j)·SF + 2⁻⁹⁰⁰ }·SF. The very small lost numbers (λ in `Audit/Common/Words.md`, section 3) are at most 2⁻¹⁰⁷⁵ for each word and each scaling, and below 2⁻⁶⁵³ in this line. The spare part of ϑ·(T+1)·n pays them, see Why, step 4; by this count the 2⁻⁹⁰⁰ alone would not;
- read the words (`:1291`), test the losses, the random test;
- subtract loss_i on the diagonal of R, downwards; read the words again (`:1300`).

**Why.** Let V_ij, i ≥ j, be the pair at a place after the scalings and the shift (`:1202, 1209, 1242-1243`), and w_i = 2^(−e_i) with the final e.

*Step 1, scales.* `scale_pow2` reports at the diagonal unless |2e_i| ≤ 900 (first scaling) and |2·e2_i| ≤ 900. So 2⁻⁹⁰⁰ ≤ w_i ≤ 2⁴⁵⁰, and w_i is exact at `:1279`. Here e2 ≥ 0, because `free` is false everywhere (`:1240`). Each word loses at most 2⁻¹⁰⁷⁵ in the first scaling; the second does not enlarge this and loses at most 2⁻¹⁰⁷⁵ again. `:1206-1208` change only places above the diagonal. So for i ≥ j
 (DMD)_ij = V_ij + [i=j∈P]·δ_i + Δ_ij, δ_i ≥ δ (`add_to_diagonal`),
 |Δ_ij|₁ ≤ 2⁻¹⁰⁴·N·w_i·w_j·(a_i + a_j) + 2⁻¹⁰⁷²,
the last term for 2d ≤ 4 words with 2·2⁻¹⁰⁷⁵ each.

*Step 2, subtractions.* `eliminate` treats P×P (`:1220`), then the rows in R in strips (`:1253`), with the same F on P. By its conclusion 2 (F J F\*)_ij is subtracted at each place with j in P, as in `pivot_tiles`. `_dense_schur` subtracts it on R×R. Each place gets at least one and at most T subtractions, T = `rounds` ≤ 128, since k ≤ 65536 means at most 128 blocks and at most 128 pieces. q_i has the squares of the whole row i of F, so `:1274` with `:1291` gives that each row has norm ≤ 1, and the sums of the Z are at most 1. All losses are finite, so r and r0 are finite, and with them every word of V and every last high word W_ij with j in P (`abs_sums`). On R×R the last words are finite if those of C′ are (`add_to_diagonal`). So Lemma 1 holds at each place, with K_ij = |h|₁ + |l|₁ + √d for the words of V_ij, and one subtraction costs at most 1.21u²K_ij.

*Step 3, the row sums.* Let C be the pairs on R×R before `:1297`. Then
 DMD = F J F\* + (0 on P, C on R×R) + diag(δ_i on P, 0 on R) + E,
where E_ij is the last pair (only for j in P), minus the errors of the subtractions, plus Δ_ij. The diagonal of E is real: it is so in M, V (test `:1191-1193`), F J F\* and C (`crt_tile`, 3, which asks that both imaginary words of the old pair are 0, that the integer sum of the product (N on the page of `crt_tile`) has no imaginary part, and that out is finite. The test looks at both words, and no step before changes them. That sum is real here: a row is multiplied with its own conjugate, with signs. out is finite: both factors come from `residues_of`, which hands in exponents equal to the number of bits for at most 32,768 rows, and with both imaginary words of the old pair equal to 0 this is enough; `arith/residue_product.md`, `crt_tile`, "When out is certainly finite"). All sums in r and r0 go upwards and start at 0. So r_i ≥ Σ_j |W_ij|₁ over j in P (or i in P) and r0_i ≥ Σ_j (|h|₁ + |l|₁) of V over the whole Hermitian row. With |last pair|₁ ≤ (1+u)|W_ij|₁
 Σ_j |E_ij|₁ ≤ (1+u)·r_i + 1.21u²·T·(r0_i + √d·n) + t_i + n·2⁻¹⁰⁷²,
 t_i = 2⁻¹⁰⁴·N·w_i·(a_i Σ_j w_j + Σ_j a_j w_j).

*Step 4, what is held.* n < 2²², since the pair has at least 16n² bytes, and N < 2⁵³, since the parts lie in memory.
- *The term t_i.* 2⁻¹⁰⁴·N·w_i is exact. The other steps are at most n + 3 roundings and the product with SF, and (1−u)^(n+3)·SF ≥ 1. A product can lose 2⁻¹⁰⁷⁵: n + 1 of them before the factor 2⁻¹⁰⁴·N·w_i ≤ 2³⁹⁹, two after it. So the held number is at least t_i − (1+2⁻²⁹)·2²²·2³⁹⁹·2⁻¹⁰⁷⁵ − 2⁻¹⁰⁷³.
- *The other terms.* RN(r_i(1+2⁻⁵¹)) ≥ r_i. ϑ = 4u²T and (T+1)n are exact. Each number passes at most 6 more roundings, the last product with SF included. All these results are 0 or sums, or above 2⁻¹⁰⁵, so nothing small is lost. (1−u)⁶·SF ≥ 1 + 2⁻³¹ > 1 + u.
- Together loss_i ≥ (1+u)·r_i + 4u²T·(r0_i + (T+1)n) + t_i − 2⁻⁶⁵³. (The lost amount is really below 2⁻⁶⁵⁴·(1+2⁻²⁸), so the last factor SF is allowed for.)

The difference to step 3 is at least u²·n·T·(4(T+1) − 1.21√2) − n·2⁻¹⁰⁷² − 2⁻⁶⁵³ ≥ 6u²n > 0; for T = 1 the bracket is 6.28. So **loss_i ≥ Σ_j |E_ij|₁**. This spare part pays all very small numbers; the added 2⁻⁹⁰⁰ is not needed for it.

*Step 5, conclusions 1 and 2.* `:1291` finds no report, `:1292` tests the losses. Lemma 3, where its t_i is δ_i ≥ δ on P and 0 on R, gives
 x\*Mx + Σ_c |f_c\*x|² ≥ Σ_(i∈P) (δ − loss_i)|y_i|² + y_R\*(C − diag(loss))y_R,
and `:1297` takes loss_i off the diagonal of C, rounded downwards, so C′ ≤ C − diag(loss).

*Conclusions 3 to 6.* The factor stays in the columns 0..k: after `eliminate` no line writes there. The reasons for the words of C′ stand in conclusion 3 itself. `:1244` adds e2 to e. In the copy for `keep_F_neg` the places above the block of the column are set to 0 (`:1286-1287`). ∎

**Used by.** `elimination/numeric.py:321`.

**Open.** Nothing.

## `_dense_schur` (lines 1304-1327)

**Assumes.**
- The rows k, …, n−1 of the pair hold, in the columns 0, …, k−1, the factor on the grid 2⁻⁹⁰, and the list of negative signs is complete. *Caller `:1255`, after `eliminate` for all rows (`:1220`, `:1251-1254`). If an entry is not on the grid, `residues_of` sets bit 4 (test `:172`).*
- In each piece of columns, each row of the factor has norm ≤ 1. *Test: `residues_of` sets bit 1 otherwise; see its section. The whole row is tested at `:1274`. Both are read at `:1291`, before anything is used.*
- n > k. *Caller `:1227`.*
- Contracts of `TileElimination.residues_of`, `modular_tile`, `crt_tile`. *At most 32,768 rows are given to `residues_of` at once (`:1315-1320`), so its list of exponents is long enough.*

**Concludes.** Outputs: the pair on R×R; the returned number.
1. For i ≥ j in R the new entry is the old one minus (F J F\*)_ij, with at most c roundings, where c ≥ 1 is the returned number. For each real part one rounding costs at most (6/5)u²·|h′| + 2⁻¹⁵¹·(2.01·|Z| + |h| + |l|), where (h, l) is the pair before, h′ the new high word and Z the number subtracted, |Z| ≤ 1. No test limits the entries of the dense way by 8d. So the size of h′ must be paid from the entry at the start and the number of subtractions; `:1276` does this with r0 and (T+1)·n.
2. Entries above the diagonal are not written: each tile that meets this part gets the number of its corner (`:1323`), and `crt_tile` then writes only on and below the diagonal.
3. The factor is only read.

**Computes.** *Exact object:* C − F_R J F_R\* on and below the diagonal. *Steps:* cut the k columns of the factor into pieces of width max(512, min(k, q)), with q = 6·10⁹/(number of residues · (n−k)) cut to a multiple of 128. For each piece and each tile: form the product of the two pieces modulo small primes, where the second factor is conjugated and its columns with sign −1 are negated. Put the residues together to the exact whole number, and subtract it from the entry, rounded once. Each entry i ≥ j lies in exactly one tile for each piece.

**Why.** *Each place comes once.* The pieces in0..in1 of the columns of F are disjoint and cover 0..k. Take one piece and i ≥ j in R. j lies in one range j_a..`col_end` of the loop `:1315`. i lies in one strip a..c of the loop `:1318`, which starts at j_a ≤ j ≤ i. Since j ≤ i < c, j lies in one tile c_lo..c_hi of the loop `:1321`. A tile with c_hi − 1 > a gets the number a − c_lo; `crt_tile` then writes the places with (column − c_lo) ≤ (row − a) + (a − c_lo), that is, column ≤ row. A tile without the number has c_hi − 1 ≤ a, so all its places have column ≤ row. This is conclusion 2, and it shows that (i, j) gets one subtraction for each piece. The returned number is the number of pieces, and it is ≥ 1 because k ≥ 1.

*What is subtracted.* `residues_of` gives the integers of row i and those of s_m·conj(F_jm), with the signs of the columns from in0 on; both rows have norm ≤ 1 in the piece, or there is a report. So `modular_tile` and `crt_tile` with the factor −1 subtract Z = Σ_m F_im s_m conj(F_jm) over the piece, |Z| ≤ 1, with the error of `crt_tile`, conclusion 1. Over all pieces the sum is (F J F\*)_ij, because the rows in R have no columns left out.

*Conclusion 3.* Only places with column ≥ k are written. The factor has the columns below k. ∎

**Used by.** `:1255`.

**Open.** Nothing.

## Other functions

For the whole file; functions with a section of their own above are left out. "Decides" names the test that makes a proposal harmless.

| function | lines | kind | remark |
|---|---|---|---|
| `_ceil_div` | 41-42 | glue | quotient of whole numbers, rounded up |
| `_pointer` | 45-46 | glue | address of an array, or none |
| `_hermitian_full` | 49-51 | proposal | full matrix from its lower triangle; only for `indefinite_candidates` |
| `_rounded` | 54-56 | proposal | product of two pairs; only for `indefinite_candidates` |
| `indefinite_candidates` | 59-125 | proposal | factor, inverse and number of signs −1 of a block that is not positive. Decides: the residual in `_Sweep.diagonal` (`:264-266`) with `:1148` or `:1292` |
| `TileElimination.candidate_factor` | 177-189 | proposal | approximate Cholesky factor and its inverse. Decides: as for `indefinite_candidates` |
| `_Sweep.__init__` | 202-212 | glue | keeps the arrays of one call of `eliminate` |
| `FactorStore.__init__` | 322-334 | glue | number and width of the chunks, hash numbers |
| `FactorStore.place` | 336-351 | glue | lists the own unknowns of each card, **with increasing places**, and numbers them in this order (used by `_tile_limits`, `_pass_range`, `FactorStore.gather_map`) |
| `FactorStore.width` | 353-354 | glue | columns of a chunk |
| `FactorStore.words` | 356-357 | glue | the same, raised to a multiple of 4 |
| `FactorStore.row_words` | 359-360 | glue | length of a stored row, with 4 words for its check number |
| `FactorStore.first_row` | 362-365 | glue | first own row that is stored for a chunk |
| `FactorStore.col_limit` | 367-369 | glue | end of the block of 512 that has the row; so the full diagonal block is stored |
| `FactorStore.row_key` | 371-372 | glue | key for the check number of a row |
| `FactorStore.allocate` | 391-395 | glue | takes room from the arena |
| `FactorStore.release` | 411-417 | glue | gives it back |
| `RowFeed.__init__` | 428-451 | glue | buffers for two requests; starts the first after the main stream |
| `pair_sum_over_ranks` | 512-526 | proposal | sum over the cards for the random test |
| `side_streams` | 532-537 | glue | the three side streams of a card |
| `provisional_exponents` | 540-557 | proposal | scales of the front. Decides: equality on all cards (`:680`), and any scale is allowed if the tests of range and size pass (`elimination/kernels/factor.cu:202-205`, `:1134-1135`) |
| `_Prefetch.__init__` | 580-587 | glue | two buffers; starts the first load |
| `_long` | 612-614 | glue | a list of whole numbers on the card |
| `PackedFront.probe` | 701-721 | proposal | adds to the vectors of the random test; it can only refuse |
| `PackedFront.row_scales` | 861-891 | proposal | the random matrix W for the scales of the rows in R. Decides: any e2 ≥ 0 is allowed; `:968` and `:1134-1148` test the result |
| `flush_out` in `PackedFront.schur_complement` | 1018-1021 | part | copies finished panels to the host, on s3 |
| `PackedFront.vector_check` | 1106-1128 | proposal | end of the random test; it can only refuse (`:1151`) |

Never called: none.
