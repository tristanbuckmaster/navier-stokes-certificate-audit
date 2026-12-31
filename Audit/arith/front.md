# arith/front.py

A *front* is a Hermitian matrix A of order n. Its first k places are called P, the others R. The main function `eliminate_front` finds a matrix S′ on R that lies below the Schur complement of A. The last two functions make a matrix of doubles that lies below a ball matrix, or below E + A\*A. The results go to the cells (`cells/elimination.py`, `cells/block_zero.py`, `cells/block_leaves.py`); the small functions are also used in `elimination/`.
**State.** All proofs are written. No point is open.
**Notation** as in `Audit/Common/Words.md`; u = 2⁻⁵³. SF = 1 + 2⁻³⁰ (`SUM_FACTOR`, line 22). RN, RU, RD: rounding to nearest, upwards, downwards.
**Pair.** Two doubles (h, l) with the exact value h + l; a complex number has one pair for each part. *Normalised* means |l| ≤ u|h|. b(V) is the sum of the moduli of all words of an entry V.
**Matrices** are read from their lower triangle: M stands for the Hermitian matrix with these entries. M ≤ X means x\*Mx ≤ x\*Xx for all vectors x.
**Fault word.** One word on the card. A kernel sets a bit in it when a test fails. *No fault* means that no bit is set when the word is read. In this file and in the cells all kernels run on one stream, in order; the only second stream copies to the host (`cells/block_leaves.py:82-102`, made at `:277`). So no report is lost there. (That the kernels made by Triton run on this stream too is a specification: `Assumptions.md`, section 8, L18.) For the uses in `elimination/` see those pages.

## `abs_sums` (lines 34-46)

**Assumes.**
- h and l have rows without gaps and the same distances in memory; l may be absent. *Test: line 41.* That l has the shape of h: *caller, at all calls under "Used by" h and l are the two parts of one pair.*
- The weights v (rows) and w (columns) are ≥ 0 or +∞, or absent (then 1). *Caller: powers of two at 439, 441, 474, 476, `cells/elimination.py:243-244` and `cells/block_zero.py:180, 182` (1/w with w from `:66` or `:457`); absent at all other calls.*
- The vectors of sums R and C are arrays of doubles ≥ 0 without gaps, of the right length. They are one and the same vector, or they do not overlap. *Caller: rows or slices of arrays that were made with the value 0: 133, 438, 473, `cells/block_zero.py:177-178`, `cells/elimination.py:242`, `elimination/factor.py:685-686, 837, 928, 1203`.*
- Fewer than 2³¹ rows and columns, so that whole numbers of 32 bits do not wrap when a block is skipped. *Memory: every matrix here is a block of a square matrix of doubles; order 2³¹ would need 3·10¹⁹ bytes.* An empty matrix, or more than 65,535·64 rows, cannot be started on the card; then line 44 stops the call.

**Concludes.** Outputs: R and C are changed in place. Nothing is returned, and the fault word is not touched. Let b_ij = b(entry i, j), so b_ij is at least the modulus of the entry.
- Without `diag`: R′_i ≥ R_i + Σ_j b_ij w_j and C′_j ≥ C_j + Σ_i b_ij v_i.
- With `diag` = 0, where R and C are the same vector and v = w: R′_i ≥ R_i + Σ_j b_ij w_j over the whole row i of the Hermitian matrix. The entry (i, i) counts once, and only the lower triangle is read.
- If all results are finite, then every word that was read is finite. A result that is not a number claims nothing.

`diag` is absent or 0 in every call. Other values are not covered.

**Computes.** Σ_j b_ij w_j and Σ_i b_ij v_i. Steps, all with RU: a_ij = sum of the moduli of the words; a_ij·w_j, added over the row inside a block of 64 rows and 256 columns; a_ij·v_i, added over the column inside the block (not for i = j if `diag` = 0); then the sums of the blocks, starting from the old R_i or C_j.

**Why.** Every step rounds upwards and all terms are ≥ 0. Each entry lies in exactly one block. A block is skipped only if its first column lies to the right of its last row, so it has no entry of the lower triangle; its parts are set to 0. If R and C are the same vector, the second addition starts from the result of the first, since both run in order on one stream. A word that is infinite or not a number makes every sum that contains it infinite or not a number, also with weight 0.

**Used by.** 213, 235, 295, 362, 363, 439, 441, 474, 476; `cells/block_zero.py:180, 182`; `cells/elimination.py:243, 244`; `elimination/factor.py:266, 293, 1210, 1245, 1246`.

**Open.** Nothing.

## `add_to_diagonal` (lines 49-55)

**Assumes.**
- h and l have rows without gaps and the same distances in memory. The function reads this only from h. *Caller: 210, 294, 413 by the test at 275-276; 451, 479 and `cells/elimination.py:488` two arrays of one shape without gaps; `cells/elimination.py:248` equal slices of such arrays; `cells/block_zero.py:194` made together at `:447`; `elimination/numeric.py:249` made together at `:235`; `elimination/factor.py:1209, 1297` by the test at `:1189`.*
- v is a number, or a vector of doubles without gaps, one for each row. *Caller: the same calls.*
- The conclusion "lower" needs sign = −1. *Caller: all calls except 210.*

Nothing is assumed of the size or the sign of v.

**Concludes.** Output: the real parts of the diagonal of h and l are overwritten. Nothing else changes, nothing is returned, no fault is reported.
- sign = −1: if the new words h′, l′ are finite, then h, l, v were finite, h′ + l′ ≤ h + l − v, and |l′| ≤ u|h′|.
- For the finiteness of both words one of them is enough: a finite l′ gives a finite h′; and a finite h′ gives a finite l′ if |l| ≤ 2u|h| (or only |l| ≤ 2¹⁰⁰⁰) before the call. *Called function: `diag_add_kernel`, `arith/kernels/front_kernels.cuh:524-538`, on its page.* `eliminate_front` uses this at 413.
- sign = +1: in the same way h′ + l′ ≤ h + l + v. This is a bound from above, not from below. At the only call, line 210, v = 0 if no pivot was raised, and then h′ + l′ = h + l exactly.
- New words that are not finite are not reported here. Who refuses them stands in the sections of the callers.

**Computes.** h + l + sign·v. Steps: x = sign·v (exact); s + e = h + x without error; l₁ = RD(l + e); h′ + l′ = s + l₁ without error.

**Why.** If h′ and l′ are finite, then s and l₁ are finite, so l and e are, and so h and x. Then both sums without error hold (contract of `sum_exact`, `arith/kernels/exact_arith.cuh:33-41`). So h′ + l′ = s + l₁ ≤ s + e + l = h + l + x. The bound for l′ is that of the error of a rounded sum. For v = 0 we have s = h, e = 0, l₁ = l.

**Used by.** 210, 294, 413, 451, 479; `cells/block_zero.py:194`; `cells/elimination.py:248, 488`; `elimination/factor.py:1209, 1297`; `elimination/numeric.py:249`.

**Open.** Nothing.

## `scale_pow2` (lines 58-76)

**Assumes.**
- h and l have rows without gaps and the same distances in memory; the function reads this only from h. *Caller: 293, 359, 360, 416 by the test at 275-276; `elimination/factor.py:1202, 1242, 1243, 1299` by the test at `:1189`; `elimination/factor.py:925` the two halves of one array; `elimination/stored_forms.py:482` by the later test at `:271`.*
- The exponents a (rows) and b (columns) are vectors of 32-bit whole numbers without gaps, or absent (then 0). The type is not tested, and 64-bit numbers would be read wrongly. *Caller: all of them come from `pow2_exponent`, which returns 32-bit numbers, and stay 32-bit in 290-292, 353-361, 415, `elimination/factor.py:922-925, 1196-1202, 1237-1244` and `elimination/stored_forms.py:474-482`.*
- The sums a_i + b_j stay inside the 32-bit whole numbers. *Caller: for finite numbers `pow2_exponent` gives −149 to 1024, and only small numbers are added. For +∞ it gives 0 (`Audit/Common/Assumptions.md`, section 8, L11; the program tests it at `arith/float_checks.py:89-93, 177`). Without this fact a sum outside the range would still be reported: at 293 by the infinite diagonal entry itself; at 359, one line before 360, because −e2 stands there alone and |E| > 900 is reported. For `elimination/` see the page of `arith/kernels/front_kernels.cuh`, `scale_pow2_kernel`.*
- The fault word is read before the result is used. *Caller: 405 for 293, 359, 360; 417 for 416; `elimination/factor.py:969` for `:925`, `:1291` for `:1202, 1242, 1243`, `:1300` for `:1299`; `elimination/stored_forms.py:523` for `:482`.*

**Concludes.** Outputs: h and l are overwritten; bit 4 of the fault word may be set. Let x be a word of a used entry (i, j), y the new word, E = a_i + b_j. If no fault is reported:
- |E| ≤ 900.
- If x is finite, then y = x·2^E exactly, or a very small loss: |y − x·2^E| ≤ 2⁻¹⁰⁷⁵, with |y| ≤ 10⁻²⁹⁰ and E ≥ −400.
- Every new high word is finite and smaller than 10³⁰⁰ in modulus.
- A pair with |l| ≤ u|h| becomes a pair with |l′| ≤ 2u|h′|. If |h′| ≥ 2⁻⁹⁶⁹, even |l′| ≤ u|h′|.
- A low word that was infinite or not a number stays so, and this **need not be reported** (only "not a number" with E < −400 is). After 293, 359 and 360 the low words enter the sums at 295, 362 and 363, and line 386 refuses a bad one. After 416 no sum follows. There a low word is finite whenever its high word is; the reason stands in `eliminate_front` under Why. For the calls in `elimination/` see `scale_pow2_kernel` on the page of `arith/kernels/front_kernels.cuh`.

With `lower` the used entries are those of the lower triangle. If there are more than 32,768 rows, entries above the diagonal are scaled too; nobody reads them, and they can only cause a needless report. The option `tolerate_underflow` = False excludes the small loss. No call uses it.

**Computes.** The matrix with entries x_ij·2^(a_i + b_j). Step: y = RN(x·2^E). Test: a report if |E| > 900, if the high word is not below 10³⁰⁰, or if RN(y·2^−E) ≠ x and (E < −400 or |y| > 10⁻²⁹⁰).

**Why.** 2^E and 2^−E are exact. For a finite x the product x·2^E can be wrong only by overflow or below 2⁻¹⁰²². Overflow gives y = ±∞, multiplying back does not give x, and |y| > 10⁻²⁹⁰, so it is reported. Below 2⁻¹⁰²² the error is at most 2⁻¹⁰⁷⁵; then multiplying back is exact and differs from x, so it is reported if E < −400. The comparison |y| < 10³⁰⁰ fails for "not a number". For the bound 2u see the page of `arith/kernels/front_kernels.cuh`. If |h′| ≥ 2⁻⁹⁶⁹, then h′ = h·2^E exactly and u|h′| is a double; |l·2^E| ≤ u|h′|, and rounding keeps the order, so |l′| ≤ u|h′|.

**Used by.** Line 287, that is 293, 359, 360, 416; `elimination/factor.py:925, 1202, 1242, 1243, 1299`; `elimination/stored_forms.py:482`.

**Open.** Nothing.

## `pow2_exponent` (lines 100-102)

**Assumes.** Nothing about v.

**Concludes.** Output: an array e of 32-bit whole numbers.
- If v is finite and v > 2⁻¹⁵⁰: 2^(e−1) ≤ v < 2^e. So −149 ≤ e ≤ 1024.
- If v ≤ 2⁻¹⁵⁰, or v is not a number: e = 0.
- If v = +∞: e = 0. *Specification: `Audit/Common/Assumptions.md`, section 8, L11, tested by the program at `arith/float_checks.py:89-93, 177`.* No claim on this page fails if it were another whole number; see `scale_pow2`.

The callers use 2^e as a scale, and no whole number is a wrong scale: `scale_pow2` tests the scaling, and `exact_pow2` (`arith/residue_product.py:321-329`) takes any whole number. In this file only `gram_lower_bound` needs the inequalities: 2^e ≤ 2v, to bound the loss by underflow, and v < 2^e, which gives e ≥ −149, so that 1/w is finite. Two callers in `cells/` need 2^e ≤ 2v for the same reason: `column_weights_of` (`cells/block_zero.py:64-66`), used in `RealBlockZero.real_leaf` (`:455`), and `batch_from_ball` (`cells/elimination.py:317`). In `elimination/` the exponents are proposals, and tests of the range decide (pages of `elimination/factor.py`, `provisional_exponents`; `elimination/numeric.py`, `eliminate_fronts.assemble`; `elimination/stored_forms.py`, `_pack_form`).

**Computes.** The exponent of v, with the PyTorch function `frexp`. The comparison with 2⁻¹⁵⁰ is false for "not a number".

**Why.** `frexp` splits v = m·2^e with 1/2 ≤ m < 1. *Specification: `Assumptions.md`, section 8, L11; CUDA math API and C11 for `frexp`, source of PyTorch 2.9.1.* `gram_lower_bound`, `RealBlockZero.real_leaf` and `batch_from_ball` rely on the half 2^(e−1) ≤ v, only against losses of very small numbers.

**In Lean.** The half 2^(e−1) ≤ v is a named hypothesis (`hL11`) of `gram_lower_bound.contract` and of `form_below_ball.contract`, beside the half v < 2^e (`hFrexp`). The Lean definition of `eliminate_front` holds it without a name (see there).

**Used by.** 194, 290, 292, 353, 435, 471; `cells/block_zero.py:66`; `cells/elimination.py:240, 317, 448`; `elimination/factor.py:73, 241, 548, 554, 922, 1196, 1237`; `elimination/numeric.py:209, 224, 231`; `elimination/stored_forms.py:85, 86, 474, 766, 793`.

**Open.** Nothing.

## `_real_diagonal` (lines 115-116)

The moduli of the real parts of the diagonal of a matrix, exact; "not a number" stays "not a number". The matrix is square (*test at 275 for 194, 290, 355; at 435 and 467 the caller gives a square matrix*). The callers use it only to choose scales, at 194, 290, 355, 435 and 467. Nothing about a form rests on it. `cells/elimination.py:25` has another function with the same name.

## `_Front.__init__` (lines 122-139)

**Assumes.** Nothing.

**Concludes.** Outputs: the fields of the object. The matrix is not copied: the object works on the arrays of the caller. The other sections use:
- `row_exp` is the number b = `bits` for all n rows;
- the sums `resid` and `magnitude` are 0 for all n rows; the counter of raised pivots and the lists of their places and amounts are 0;
- `residue_plan` is made for products of 2b bits, for complex numbers exactly if the matrix is complex.

**Computes.** Constants only.

**Why.** Read off from the lines.

**Used by.** 283.

**Open.** Nothing.

## `_Front.on_grid` (lines 144-148)

**Assumes.**
- `ints` comes from `to_integers` with b bits and row exponents b. Its contract: |x − N·2^−b| is at most `rest`, in the Euclidean norm of the row, for the whole numbers N that it stores. *Called function: `arith/residue_product.py:368-413`. The row exponents come from `_Front.__init__`.*
- The fault word is read before the result is used. *Caller: 405.* The function reads the word, changes it and writes it back in separate steps (146-147). *This loses nothing, because everything runs on one stream; see the top of the page.*

**Concludes.** Outputs: the same object; bit 4 of the fault word. If no fault is reported, then `rest` = 0 in every row. So the stored rows are exactly N·2^−b with whole numbers N (for complex numbers in both parts).

**Computes.** The test `rest` ≠ 0, for every row.

**Why.** A `rest` that is not a number is ≠ 0 and sets the bit too. If `rest` = 0, the row and N·2^−b have distance 0.

**Used by.** 160, 166, 246.

**Open.** Nothing.

## `_Front.update` (lines 153-169)

**Assumes.**
- The columns a0 ≤ m < a1 lie to the left of c0, and r0 = c0 or r0 ≥ c1. *Caller: 254 (a1 = c0; r0 = c0 in the first pass, r0 = k ≥ c1 in the second); 369 (a1 = c0 = r0 = k).*
- The row exponents are b. *`_Front.__init__`.*
- The fault word is read later. *Caller: 405.*

Nothing is assumed of the stored columns a0..a1. That they are whole numbers times 2^−b is tested by `on_grid`.

**Concludes.** Outputs: the stored pairs at the places (i, j) with r0 ≤ i < r1, c0 ≤ j < c1, j ≤ i; bits of the fault word; the returned number ρ ≥ 1. No other place changes. Let F be the stored values in the columns a0..a1. If no fault is reported:
- each of these places has had exactly ρ subtractions (defined under `_Front.subtract_lower`), of numbers Z₁, ..., Z_ρ with |Z_p| ≤ 1;
- Z₁ + ... + Z_ρ = Σ_m F_im·conj(F_jm), a0 ≤ m < a1, exactly.

The rounding error is stated for each single subtraction. It is added up in `eliminate_front`, because the total depends on all subtractions from the same place.

**Computes.** M_ij − Σ_m F_im·conj(F_jm). The columns are cut into ρ pieces. For each piece the factors are read as whole numbers, the product is formed exactly, and it is subtracted once.

**Why.** The pieces are disjoint and cover a0..a1. For each piece the rows are cut into disjoint strips that cover r0..r1, and `subtract_lower` treats every place of a strip once. The widths are at least 1: the piece is at least `block` wide, the strip at least 256 rows high.

**Used by.** 254, 369.

**Open.** Nothing.

## `_Front.subtract_lower` (lines 171-184)

**One subtraction** (used on the whole page): the pair V = (h, l) is replaced by V′ = (h′, l′), and Z is the exact number that is taken off. For each of the two parts: if h′ is finite, then h and l are finite, |l′| ≤ u|h′|, and

|V′ − (V − Z)| ≤ (6/5)u²·|h′| + 2⁻¹⁵¹·(2.01·|Z| + |h| + |l|).

**Assumes.**
- `ints_left` and `ints_right` hold the rows a..c, and the rows from c_start on, of the same columns, with `rest` = 0 and row exponents b; the right one conjugated. *Caller: 168, from 160 and 166 by `on_grid`.*
- One subtraction as above is what `crt_tile` does if no fault is reported. *Called function: `crt_tile`, `arith/residue_product.py:443-464`, conclusion 1 of its section, with α = −1. The buffer comes from `modular_tile` (416-440); both factors have the same columns.*
- The fault word is read later. *Caller: 405.*

**Concludes.** Outputs: the stored pairs at the places (i, j) with a ≤ i < c, c_start ≤ j < j_end, j ≤ i; bits of the fault word. If no fault is reported, each of these places has had exactly one subtraction, of Z = Σ_m F_im·conj(F_jm) over the columns held by the two factors, and |Z| ≤ 1. No other place changes.

**Computes.** The product in tiles of 4096 rows and 8192 columns (4096 for complex numbers): first modulo several small numbers, then as a whole number N, then Z = N·2^(−2b).

**Why.** The tiles are disjoint and cover all places with j ≤ i. A tile that meets the diagonal gets the distance i − j of its corner, and then only the places with j ≤ i are written. The other tiles lie below the diagonal. `to_integers` reports a fault unless the Euclidean norm of every row of N is at most 2^b; so |Z| ≤ 1 by Cauchy-Schwarz.

**Used by.** 168.

**Open.** Nothing.

## `_Front.diagonal_block` (lines 186-217)

**Assumes.**
- The row exponents are b. *`_Front.__init__`.*
- No pivot is raised. *Caller: `cells/block_leaves.py:375`, `cells/block_zero.py:417`, `cells/elimination.py:539-540` refuse every result with a raised pivot.*
- `product_of_integers` does one subtraction at each place of the lower triangle. `to_integers` with `quantise` writes N·2^−b exactly. Reading this again gives the same N with `rest` = 0, **or a fault is reported**: the second call forms its norm anew from the rounded words, and this norm can be a little larger (`to_integers`, conclusion 6). So `rest` = 0 is used only together with "no fault". *Called functions: `arith/residue_product.py:467-496, 368-413`.*
- The Cholesky kernel changes only its work arrays, the counter and the two lists of raised pivots. If the counter stays 0, all amounts in the list stay 0. *Called function: `cholesky_block_kernel`, `arith/kernels/front_kernels.cuh:170-263`, on its page; the lists start with 0 by `_Front.__init__`.* This is needed: an amount that is not counted would raise the matrix, and nobody would know.
- The fault word is read later. *Caller: 405.*

**Nothing is assumed of the candidate** L that the block Cholesky kernel proposes (`arith/kernels/front_kernels.cuh:170-263, 360-429`), nor of its inverse T.

**Concludes.** Let G be the pairs stored in the block c0..c1 at the call. Outputs:
- the whole block of Mh and Ml, also above the diagonal: it now holds F, with entries N·2^−b;
- `resid` in the rows c0..c1;
- the returned whole numbers: those of conj(F), with row exponents b, and `rest` = 0 if no fault is reported;
- `inverses[c0]`: a proposal, used only in `panel` and at line 349;
- the counter and the list of raised pivots; bits of the fault word.

If no fault is reported and no pivot is raised: every row of F in this block has Euclidean norm ≤ 1. For each place j ≤ i one subtraction of Z = (FF\*)_ij from G_ij gives a pair with high word W_ij and |value| ≤ (1+u)·|W_ij|. And `resid`_i grows by at least Σ_j |W_ij| over the whole Hermitian row i of the block.

If a pivot was raised, the raised amounts have been added to the diagonal of G. This case is not covered; the three callers above refuse it.

**Computes.** A factor F of the block and its residual G − FF\*. Steps: a candidate L in pairs of doubles; F = L rounded to the grid 2^−b; the exact product FF\*; one subtraction, of which only the high word is kept; the sums of |W| with `abs_sums`.

**Why.** With no raised pivot the amounts added at 210 are 0, and the value of G stays the same (`add_to_diagonal`). Its two words on the diagonal can change only if the pair was not normalised. In `eliminate_front` it is, since line 294. F is what `to_integers` leaves in the array. The returned numbers are the same N; for a complex matrix they are read a second time from the array, conjugated. The value W + l′ has modulus ≤ (1+u)|W|, because |l′| ≤ u|W|. The sums are the conclusion of `abs_sums` with `diag` = 0; for complex W it adds |Re W| + |Im W| ≥ |W|.

**Used by.** 244.

**Open.** Nothing.

## `_Front.panel` (lines 219-238)

**Assumes.**
- `ints_right` are the whole numbers of conj(F) for the block c0..c1, with `rest` = 0 and row exponents b. *Caller: 250, from 244 (`diagonal_block`) or 246 (`on_grid`).*
- r0 ≥ c1. *Caller: 250; r0 = c1 in the first pass, r0 = k in the second.*
- `product_of_integers` and `to_integers` as in `diagonal_block`. *Called functions, `arith/residue_product.py:467-496, 368-413`.*
- The fault word is read later. *Caller: 405.* `to_integers` is called here with inner exponents (223, 229) and then reports an inner exponent out of range to the second word, `'torch'` (`arith/residue_product.py:390`). *No kernel writes to that word, and 405 reads both words. So nothing is lost.*

**Nothing is assumed of the stored inverse** T, nor of the product X that is formed with it.

**Concludes.** Let B be the pairs stored in the rows r0..r1 and the columns c0..c1 at the call. Outputs: these places, which now hold F with entries N·2^−b; `resid` in the rows r0..r1 and c0..c1; bits of the fault word. If no fault is reported:
- every row of this part of F has Euclidean norm ≤ 1;
- at each place one subtraction of Z = Σ_m F_im·conj(F_jm), c0 ≤ m < c1, from B_ij gives a pair with high word W_ij and |value| ≤ (1+u)·|W_ij|;
- `resid`_i grows by at least Σ_j |W_ij|, and `resid`_j by at least Σ_i |W_ij|.

`row_weights` is absent in the only call. The option is not covered.

**Computes.** F ≈ B·L^(−\*) and the residual B − F·L\*. Steps: X ≈ B·T\* in whole numbers with 94 and 110 bits; F = X rounded to the grid 2^−b; the exact product; one subtraction, only the high word is kept; the sums.

**Why.** As for `diagonal_block`, with `abs_sums` without `diag`. The strips of rows are disjoint and cover r0..r1, so each place counts once in its row and once in its column.

**Used by.** 250.

**Open.** Nothing.

## `_Front.columns` (lines 240-255)

**Assumes.**
- The cut into blocks is the same in both passes. *Caller: 307 and 368 give the same columns 0..k, and `block` does not change.*
- In the second pass (`first` = False) the rows c0..c1 hold the factor of the first pass. *Caller: 307 comes before 368, and 359-363 change only rows of R.* That these rows are whole numbers times 2^−b is tested by `on_grid`.
- The row exponents are b. *`_Front.__init__`.*
- No raised pivot; the fault word is read later. *As for `diagonal_block`.*

**Concludes.** Let Q be the set of places (i, j) with c0 ≤ j < c1, and j ≤ i < r1 in the first pass, r0 ≤ i < r1 in the second. Let V_ij be the pair at (i, j) at the call. Outputs: the places Q, which now hold F; in the first pass also the places above the diagonal inside the diagonal blocks; `resid`; `inverses`; the raised pivots; bits of the fault word; the returned number ρ. If no fault is reported and no pivot is raised:
- the entries of F are N·2^−b;
- at each place of Q there have been R_ij subtractions, starting from V_ij, with 1 ≤ R_ij ≤ ρ, each of a number Z with |Z| ≤ 1. The sum of all Z is Σ_m F_im·conj(F_jm), where m runs from c0 to the end of the block that contains j;
- let W_ij be the high word of the last pair, before F was written there. Then |last value| ≤ (1+u)·|W_ij|, and `resid`_a grows by at least the sum of |W_ij| over all places of Q in row a or in column a. A place (a, a) counts once.

**Computes.** The factor, column block by column block. At most `block` columns: `diagonal_block` in the first pass, then `panel`. More columns: cut in the middle, at a multiple of `block`; do the left half; subtract its product from the right half with `update`; do the right half.

**Why.** By induction on the number of blocks. The middle lies strictly between c0 and c1, because with t ≥ 2 blocks the left half has at least 1 and at most t − 1 of them. A place in the left half is treated only by the left call. A place in the right half gets the ρ₁ subtractions of `update` and then those of the right call. The returned number is the larger of "left" and "ρ₁ + right".

**Used by.** 253, 255, 307, 368.

**Open.** Nothing.

## `eliminate_front` (lines 258-418)

A is the exact Hermitian matrix given by the lower triangle of Mh + Ml at the call.

**Assumes.**
- Mh and Ml are square, of one layout, with rows without gaps; `block` is a multiple of 256. *Test: 275-277.*
- For complex matrices the diagonal is real. *Test: 278-280; a part that is not a number fails.*
- k ≥ 1. *Test: for k = 0 a kernel would be started on an empty matrix, which fails (294); at the latest the maximum of an empty array fails (394).*
- k ≤ n, and P are the unknowns to be eliminated. *Caller: k is the number of interior unknowns, which come first: `cells/block_leaves.py:363, 367`, `cells/block_zero.py:406`, `cells/elimination.py:500`.*
- Mh and Ml do not overlap, and nobody else needs their old content. *Caller: fresh matrices at `cells/block_leaves.py:363, 367` and `cells/block_zero.py:402, 413`; at `cells/elimination.py:533-534` a copy is made first.*
- n < 2²², and ρ < 2²⁴ for the number of rounds. *Test: 380.*
- `margin` and `margin1` are whole numbers. *Caller: 3 and 1 in all three calls.* Their size does not matter: `scale_pow2` reports a sum of exponents outside −900..900.
- No fault report is lost. *One stream, see the top of the page; the word is read at 405 and 417, after all kernels of this function.* An older report that is still in the word can only make the call fail.

Nothing is assumed of the size of the entries, of the low words, of `weights2`, of `delta`, or of the random numbers.

**Concludes.** Outputs: the report; the arrays Mh and Ml; the fault word; the state of the default random generator of the card (300-303, used only for the test with random vectors). In the arrays: the places R × R, lower triangle, hold S′; the columns of P hold the factor, which nobody reads later; above the diagonal the content has no meaning. All callers read S′ from the lower triangle only (`cells/block_zero.py:206`, `cells/block_leaves.py:426, 431`).

If the call returns and `n_raised` = 0, then:
- all words of Mh and Ml in the lower triangle were finite at the call, also those on the diagonal, on the places P and on R. So a pair with such a word that is not finite is refused. *Reason:* the word makes one of the sums m_i not finite, hence bound_i, and then the tests 386 and 406 stop the call, if no earlier test does (Why, step 1). This part needs no assumption on `n_raised`. `form_below_ball`, `gram_lower_bound`, `eliminate_y` (`cells/elimination.py`) and `cell_form` leave this test to this function;
- all words of S′ in the lower triangle are finite and its diagonal is real;
- in this triangle the high words h′ are below 10³⁰⁰ in modulus, and |l′| ≤ 2u|h′|, for real and imaginary parts. Where |h′| ≥ 2⁻⁹⁶⁹, even |l′| ≤ u|h′|. `congruence_pair` (`cells/block_zero.py:202`), `ball_of_pair` (`arith/balls.py:1184`) and the ball with radius 0 at `cells/elimination.py:541-543` use this;
- there are whole numbers e_i with, for all x = (x_P, x_R),

  x\*Ax ≥ x_R\* S′ x_R + 2nu²·Σ_{i ∈ P} 4^{e_i}|x_i|²;

- so A is positive definite on P, and S′ lies below the Schur complement: x_R\* S′ x_R is at most the minimum of x\*Ax over x_P.

*The report.* The callers read only `n_raised`, the number of raised pivots. The other entries are for information.

*Branches and options.*
- `n_raised` > 0 (lines 309-340): the call can return, but nothing is claimed. All three callers refuse it: `cells/block_leaves.py:375`, `cells/block_zero.py:417`, `cells/elimination.py:539-540`.
- `spare` (310, 324-340), `exp2_given` (358) and `restore_scale` = False (414): not covered. No call sets them.
- `n_add`: 0 in all calls. A larger value only enlarges the bound; covered.
- `vector_test`: covered with both values. The test can only refuse, also when its number is not a number (409).
- k = n: covered; there is no S′.
- The other options keep their defaults in all calls (`bits` 90, `delta` 10⁻²¹, `block` 512, and so on). The claim does not use their values; `bits` is tested in `to_integers`.

*If the call fails* (a fault, a residual above `delta`, the vector test, another failed test), it returns nothing, and Mh and Ml are destroyed. The call at `cells/block_leaves.py:374` is caught at `:378`, the one at `cells/block_zero.py:416` at `cells/block_leaves.py:304`, the one at `cells/elimination.py:537` at `cells/block_leaves.py:394`. The block, or every block of its group that has no result yet, is marked as failed. The matrices were made for this call and nobody reads them again. After `cells/block_leaves.py:378` without a fault the program goes on with the next block (`:383`) and makes new matrices for it (`:367`), from data that this function does not touch. Blocks that were finished before keep their results; the fault word was read for them (`:377`). So nothing of the failed call is used.

**Computes.** The Schur complement A_RR − A_RP·A_PP⁻¹·A_PR, from below.
1. Scales 2^{e_i} near the root of the diagonal entry (290) or near `weights2` (292). V = the entries times 2^(−e_i−e_j), with `scale_pow2`. `delta` is taken off the diagonal of P.
2. The factor of P with `columns`, first pass.
3. From products with random vectors a second scale for the rows of R: 2^{e2_i}. The number e2_i is added to e_i. V₀ is the matrix after this scaling.
4. The factor for the rows of R with `columns`, second pass. The product of these rows is taken off R × R with `update`; this leaves S₀.
5. m_i = `magnitude`_i ≥ Σ_j b(V₀)_ij and r_i = `resid`_i, both from `abs_sums`. ρ ≥ the number of subtractions at every place, from `columns` and `update`. η = 4u²(ρ + 2·`n_add`), exact.
6. bound_i = RN(RN(RN(r_i(1 + 4u)) + RN(η·RN(m_i + (ρ+1)n)))·SF).
7. Tests: no fault (405); bound_i ≤ `delta` for i in P, and all bound_i finite (385-386, 406); the vector test (409).
8. bound_i is taken off the diagonal of S₀ with `add_to_diagonal` (413), and the scales are taken back with `scale_pow2` (416). This is S′. The fault word is read again (417).

**Why.** Let the call return with `n_raised` = 0. Row i always means the whole row of the Hermitian matrix, read from the lower triangle. e_i is the final exponent, after 361. If k = n, leave out everything about R.

1. *Finite words.* All bound_i are finite (386). They are formed from terms ≥ 0, so all r_i and m_i are finite, and with them all words of V₀ and all high words W_ij of the residuals (`abs_sums`). Going back: 294 gives finite words only from finite ones; 293, 359, 360 leave a bad low word bad and report a bad high word. So all words of A were finite. In S′ all high words are below 10³⁰⁰, because 417 found no report of 416. A high word that is not finite stays so at 413 and 416, so those of S₀ were finite. Every place of R × R has had at least one subtraction (`_Front.update`, ρ ≥ 1); so in S₀ also l is finite and |l| ≤ u|h|. Line 413 keeps both (`add_to_diagonal`). Line 416 gives |l′| ≤ 2u|h′|, and u|h′| if |h′| ≥ 2⁻⁹⁶⁹ (`scale_pow2`). At every place where products are subtracted, the last high word is finite; so all pairs before it are finite (`_Front.subtract_lower`).

2. *Real diagonal.* The imaginary parts of the diagonal are 0 at the call (278-280). Scaling keeps a 0; 294 and 413 change only real parts. A product at the place (i, i) is Z = Σ_m |F_im|², a real number. So one subtraction has h = l = 0 and Z = 0 in the imaginary part. It gives |h′ + l′| ≤ (6/5)u²|h′| and |l′| ≤ u|h′|, hence h′ = l′ = 0.

3. *All subtractions at one place.* Let the pair V⁰ get t subtractions, V^s from V^(s−1) and Z_s, |Z_s| ≤ 1. Put β = b(V⁰), ε_s = V^s − (V^(s−1) − Z_s), and T_s = |ε₁| + … + |ε_s|. Then |V^s| ≤ a_s with a_s = β + s + T_s. Let h_s, l_s be the words of V^s. For s ≥ 1, |l_s| ≤ u|h_s| gives |h_s| ≤ (1+2u)|V^s| and |h_s| + |l_s| ≤ (1+4u)|V^s|. For s = 0, |h_0| + |l_0| ≤ β. Line 210 can stand between two subtractions. As no pivot was raised, it adds 0: the value of the pair stays the same, and the new words have |l| ≤ u|h| (`add_to_diagonal`), so |h_s| + |l_s| ≤ (1+4u)|V^s| holds for them too. The bound of one subtraction, for complex entries joined by the triangle inequality for the two parts, gives with 2⁻¹⁵¹ = 2⁻⁴⁵u², |Z_s| ≤ 1 ≤ a_s and a_(s−1) ≤ a_s

   |ε_s| ≤ u²a_s·[(6/5)(1+2u) + 2⁻⁴⁵(2.01 + 1 + 4u)] ≤ 1.21u²(β + s + T_t).

   Added over s: T_t(1 − 1.21u²t) ≤ 1.21u²(tβ + t(t+1)/2). As t ≤ ρ < 2²⁴ (380), 1.21u²t < 2⁻⁸¹, so **T_t ≤ (5/4)u²(ρβ + ρ(ρ+1)/2)**. (Lemma 1 on the page `elimination/factor.md` is the same kind of estimate. It is not used here: it asks for at most 2²² subtractions, and that each sum Z₁ + … + Z_s is at most 1 in modulus. The step above needs neither.)

4. *What was factored.* Let F be the last content of the columns of P in all n rows, with 0 above the diagonal blocks. Let S₀ be the content of R × R before 413, and Θ = V₀ − FF\* − (S₀ on R × R, 0 elsewhere). Look at a place (i, j), j ≤ i. By `_Front.columns` (307 for the rows of P, 368 for those of R) and `_Front.update` (369), the numbers Z taken off there add up to (FF\*)_ij: for j in P the sum over m ends with the block of j, and F_jm = 0 after it. So the last pair is (V₀ − FF\*)_ij + Σ_s ε_s. On R × R it is S₀, so |Θ_ij| ≤ T_t. For j in P its modulus is at most (1+u)|W_ij|, so |Θ_ij| ≤ (1+u)|W_ij| + T_t. The sum r_i contains |W| for all places of row i that have a column in P, and m_i ≥ Σ_j b(V₀)_ij. Hence

   Σ_j |Θ_ij| ≤ (1+u)r_i + (5/4)u²(ρm_i + nρ(ρ+1)/2).

5. *The computed bound is larger.* η ≥ 4u²ρ and (ρ+1)n < 2⁴⁷ are exact doubles. RN(r_i(1+4u)) ≥ (1−u)(1+4u)r_i ≥ (1+u)r_i if r_i ≥ 2⁻¹⁰²²; for smaller r_i it is ≥ r_i ≥ (1+u)r_i − 2⁻¹⁰⁷⁴. Each other way through the formula has at most four roundings, all of numbers ≥ 2⁻¹⁰⁴, and (1−u)⁴·SF ≥ 1 + 2⁻³¹. So

   bound_i ≥ (1+u)r_i + 4u²ρ(m_i + (ρ+1)n) − 2⁻¹⁰⁷⁴.

   With 4 this gives bound_i − Σ_j |Θ_ij| ≥ (4 − 5/8)ρ(ρ+1)nu² − 2⁻¹⁰⁷⁴ ≥ **6nu²**, because ρ(ρ+1) ≥ 2.

6. *The first scalings.* D = diag(2^(−e_i)). An entry of P × P is scaled once (293), an entry in a row of R twice (293, then 359 or 360). A word loses at most 2⁻¹⁰⁷⁵ each time (`scale_pow2`). The second factor is at most 2⁹⁰⁰, because no fault was reported (`scale_pow2`: |E| ≤ 900). An entry has at most four words. So V₀ = DAD + Λ − (δ on the diagonal of P) − Δ, with δ = `delta`, |Λ_ij| ≤ 4·2⁻¹⁰⁷⁵(2⁹⁰⁰ + 1) ≤ 2⁻¹⁷², and a diagonal Δ ≥ 0, which is what 294 takes off too much.

7. *The last scaling.* Let S₁ be the content of R × R after 413. By `add_to_diagonal`, S₀ − diag(bound) − S₁ is diagonal and ≥ 0. Line 416 multiplies by 2^(e_i+e_j). A word loses at most 2⁻¹⁰⁷⁵, and only where e_i + e_j ≥ −400. So |S′_ij − 2^(e_i+e_j)·(S₁)_ij| ≤ 2⁻¹⁰⁷³ there, and both are equal elsewhere.

8. *Together.* For x put y = D⁻¹x, so |y_i| = 2^(e_i)|x_i|. For a Hermitian H, |y\*Hy| ≤ Σ_ij |H_ij||y_i||y_j| ≤ Σ_i |y_i|²·Σ_j |H_ij|, by 2|y_i||y_j| ≤ |y_i|² + |y_j|². Hence, with 6, 4 and 5,

   x\*Ax = y\*(DAD)y ≥ y\*V₀y + δ|y_P|² − n2⁻¹⁷²|y|²
   = |F\*y|² + y_R\*S₀y_R + y\*Θy + δ|y_P|² − n2⁻¹⁷²|y|²
   ≥ y_R\*S₀y_R + δ|y_P|² − Σ_i bound_i|y_i|² + 5nu²|y|², because 2⁻¹⁷² ≤ u².

   On P, bound_i ≤ δ (385). On R, y_R\*(S₀ − diag(bound))y_R ≥ y_R\*S₁y_R. By 7, y_R\*S₁y_R differs from x_R\*S′x_R by at most the sum of 2⁻¹⁰⁷³|x_i||x_j| over the pairs with e_i + e_j ≥ −400. There |x_i||x_j| = 2^(−e_i−e_j)|y_i||y_j| ≤ 2⁴⁰⁰|y_i||y_j|, so the difference is at most n2⁻⁶⁷³|y_R|² ≤ nu²|y_R|². So

   x\*Ax ≥ x_R\*S′x_R + 4nu²·Σ_i 4^(e_i)|x_i|², the sum over all i.

   This is more than the claim. For x_R = 0 it says that A is positive definite on P. It holds for every x_P with the same x_R; this is the claim on the Schur complement.

The vector test (409) and the proposals (344-358) are not used. (The constants were computed once with exact fractions.)

**Used by.** `cells/block_leaves.py:374`, `cells/block_zero.py:416`, `cells/elimination.py:537`. A self-test puts a wrapper around the function and hands every argument on (`checks/selftest_stage.py:1697-1709`).

**Lean.** `eliminate_front.contract`, about the definition `eliminate_front`, whose steps are those of the array model of the old proofs. `Audit/Common/FrontSumsModel.lean` and `FrontAddScaleModel.lean` tie three kernels to this model: the sums of `fk_abs_sums` (code 0, N2) are exactly `absSumsRow`, `absSumsCol`, `absSumsSame`; the words of `diag_add_kernel` are exactly `diagAdd`; without the bit of the fault word the words of `scale_pow2_kernel` are `scalePow2` and `ScaleNoReport` holds. `to_integers` and `product_of_integers` are not tied to the model (only `product_words`: the low word is at most u times the high word, and zero gives zero), and no theorem joins the calls into `eliminate_front`. It assumes: `bits` = 90 (*caller: all three calls keep the default*); k ≤ n; the facts on the card library of the old proofs; and, through the definition, that the call passes its tests and reports no fault. It gives what is listed under Concludes for `n_raised` = 0, with e_i the exponents of the report. Not in Lean: other values of `bits` (the bound of one subtraction that it uses is proved for 90); runs with `n_raised` > 0, so also the finite words of A only for `n_raised` = 0; an example of one run that passes all tests. The definition takes the exponent of `frexp` with 2^(e−1) ≤ v < 2^e, so it holds L11 without a named hypothesis. The proof on this page does not need L11: it holds for any whole numbers e_i. For k = n the definition also asks that a second reading of the diagonal blocks of the factor, which the program then does not make, would report nothing.

**Open.** Nothing.

## `gram_lower_bound` (lines 421-452)

A is the exact m × n matrix of the pair that is given; E is the exact Hermitian matrix given by the lower triangle of the second pair.

**Assumes.**
- Both imaginary words of each diagonal entry of E are 0. *Caller: `cells/elimination.py:485`; E comes from `form_below_ball` at `:394`, which sets both to 0 (465, 466).*
- E has exactly n rows and n columns. The test at `arith/residue_product.py:451` lets a larger E pass without a report, and then 441 would write behind the vectors of length n. *Caller: `cells/elimination.py:485`. There E is cut to the first n_x rows and columns (`:394`). A is the transpose of a product whose first factor has n_x rows (`:478-479`: the block of F with the rows of the multipliers and the n_x unknowns, transposed at `:388`), so n = n_x.*
- A row of the two factors has fewer than 2³¹ real numbers, which `to_integers` assumes: m < 2³¹ for real A, m < 2³⁰ for complex A. *Caller: `cells/elimination.py:476` tests that A has fewer than 8192 rows.* The proof uses no other limit for m.
- n < 2²². *Memory: the result has 32n² bytes; n = 2²² would need 5.6·10¹⁴ bytes on one card.*
- 24 ≤ `bits` ≤ 124. *Test: `arith/residue_product.py:373`; the only call gives 72.*
- `error_bound`: the four single bounds and the joint inequality of its section. Step 5 below also uses its bound from above: each of the four numbers of row i is at most 1.01·(`norm`_i + `rest`_i). `to_integers`: `norm` is at least the norm of a row and `rest` at least its distance from the stored whole numbers; without a report norm < 10¹⁰⁵ and rest ≤ 2⁶⁰⁴. *Called functions: `arith/residue_product.py:536-545, 368-413`.*
- `product_of_integers` has at each place the error of one subtraction, with E in the place of V and the sign +. *Called function: `arith/residue_product.py:467-496`; it needs nothing of the size of E.*
- 2^e ≤ 2v for the result e of `pow2_exponent`. *That section (L11).*
- The fault word is read before the result is used. *Caller: the result goes from `cells/block_leaves.py:367` to `eliminate_front` at `:374`, which reads the word at 405. Between them no line clears the word.*

Nothing is assumed of the size of the words of A or E, neither of the high words nor of the low words. Finite entries need no assumption either. For A: *test `arith/kernels/residue_product.cu:245-247`, a norm that is not below 10¹⁰⁵ is reported.* A word of E or of the product that is not finite makes the same word of M and of M′ not finite, and then nothing is claimed. *Later test: `eliminate_front` refuses such an M′ (386).* Line 450 mostly stops earlier, because the shift contains the sums of all these words. But this hangs on what `clamp` (449) does with "not a number", so it is not named as supplier.

**Concludes.** Outputs: a new pair of matrices, whose lower triangle gives M′; a number, which the caller stores and never reads; bits of the fault word. A and E are not changed; E is used again for the next frequency.

If no fault is reported and all words of M′ in the lower triangle are finite: M′ ≤ E + A\*A, and the diagonal of M′ is real. A word that is not finite is refused by `eliminate_front` (386; the first of its conclusions).

*If the call fails* (450), it returns nothing. The failure is caught at `cells/block_leaves.py:378`, and the program may go on with the next block. That block forms A anew and uses the same E, which this function does not change. A fault that was set before is found when the failure is caught, and then the whole group is given up.

E absent, and real matrices: covered by the same formulas, but no call uses them. `n_add` (2 in the call) only enlarges the shift; no caller's claim needs it.

**Computes.** E + A\*A from below.
1. M = E + A\*A in pairs, lower triangle, by the exact product of whole numbers. The error at (i, j) is at most ρ¹_i κ¹_j + ρ²_i κ²_j + 2⁻¹⁰⁵|M_ij| + 2⁻¹⁵¹ b(E)_ij, with the four vectors of `error_bound`.
2. Scales w_i = 2^{e_i} near the larger of the norm of column i of A and the root of |M_ii|. T(q) = Σ_j q_j/w_j, a sum in any order with RN.
3. shift_i = max(2⁻⁶⁰⁰, SF²·w_i·[ρ¹_i T(κ¹) + κ¹_i T(ρ¹) + ρ²_i T(κ²) + κ²_i T(ρ²) + 2⁻¹⁰⁴(1 + 2·`n_add`)·Σ_j b(M)_ij/w_j + 2⁻¹⁴⁵·Σ_j b(E)_ij/w_j]), with RN; the last two sums are from `abs_sums`.
4. Test: every shift is finite (450). Then shift_i is taken off the diagonal with `add_to_diagonal`.

**Why.** Let no fault be reported and all words of M′ in the lower triangle be finite. Row i of the two factors holds conj(A_ki) and A_ki, k = 1..m. Put N_i = `norm`_i + `rest`_i. It is the same for `left` and `right`: both come from the same words by the same steps in the same order, and `conj` only changes the sign of some whole numbers (`arith/kernels/residue_product.cu:364-365`).

1. *Finite numbers.* By `add_to_diagonal` the shift and all words of M are finite, so the words of E are too (`crt_tile`, conclusion 1). All terms of the shift are ≥ 0 and finite or +∞. The number v_i under `pow2_exponent` is at most 2⁵¹², since norm < 10¹⁰⁵ and the root of a double is below 2⁵¹². So −149 ≤ e_i ≤ 513, and w_i and 1/w_i are exact, finite and above 0. The sums T are finite, because 1/w_j ≤ 2¹⁴⁹ and the four vectors are at most 2⁶⁰⁵. So 0·∞ does not occur, and `clamp` does not meet "not a number".

2. *The error of M.* Let j ≤ i, and Err_ij = M_ij − E_ij − (A\*A)_ij. Write x, y for row i of the first and row j of the second factor, x̃, ỹ for the stored whole numbers divided by their power of two, and Z = Σ_k x̃_k ỹ_k. By Cauchy and Schwarz

   |Z − (A\*A)_ij| ≤ |Σ(x−x̃)y| + |Σx̃(y−ỹ)| ≤ rest_i·norm_j + N_i·rest_j, and |Z| ≤ N_i N_j.

   M_ij differs from E_ij + Z by at most (6/5)u²|M_ij| + 2⁻¹⁵¹(2.01|Z| + b(E)_ij) (`crt_tile`, conclusion 1, with moduli). As (6/5)u² ≤ 2⁻¹⁰⁵ and 2.01·2⁻¹⁵¹ ≤ 2⁻¹⁴⁵, the joint inequality of `error_bound` gives

   |Err_ij| ≤ ρ¹_i κ¹_j + ρ²_i κ²_j + 2⁻¹⁰⁵b(M)_ij + 2⁻¹⁵¹b(E)_ij.

   For j > i, |Err_ij| = |Err_ji| has the same bound with i and j exchanged. On the diagonal the two rows of whole numbers are conjugate to each other, so N is real; both imaginary words of E_ii are 0; so both imaginary words of M_ii are 0 (`crt_tile`, conclusion 3).

3. *What is to be shown.* Let Σ_i be the exact value of w_i·[ … ] in step 3 of Computes, with exact sums T, without SF² and without `n_add`. By 2, w_i·Σ_j |Err_ij|/w_j ≤ Σ_i. **Claim: shift_i ≥ Σ_i.** Then, by 2|x_i||x_j| ≤ (w_i/w_j)|x_i|² + (w_j/w_i)|x_j|²,

   |x\*Err x| ≤ Σ_i |x_i|²·w_i·Σ_j |Err_ij|/w_j ≤ Σ_i shift_i|x_i|²,

   so x\*(E + A\*A)x ≥ x\*Mx − Σ_i shift_i|x_i|² ≥ x\*M′x, by `add_to_diagonal`.

4. *Roundings.* Every number passes at most n + 9 roundings to nearest: 1 for q_j/w_j, n − 1 in the sum T, 1 for a product, 5 for the sum of six terms, 1 for w_i, 2 for SF². As n < 2²², (1 − (n+9)u)·SF² ≥ 1 + 2⁻³⁰. A product below 2⁻¹⁰²² can lose 2⁻¹⁰⁷⁵ besides; a sum cannot. The products are n in each T, six in the bracket, and three after it. So the number H_i before `clamp` is at least (1 + 2⁻³⁰)Σ_i − L_i with

   L_i ≤ 1.01·2⁻¹⁰⁷⁵·[w_i·(n(ρ¹_i + κ¹_i + ρ²_i + κ²_i) + 6) + 3].

5. *The loss L_i is small against Σ_i.* If Σ_i ≤ 2⁻⁶⁰⁰, then shift_i ≥ 2⁻⁶⁰⁰ ≥ Σ_i. Otherwise let z be the root of Σ_i, so z > 2⁻³⁰⁰.
   - ρ¹_i ≥ 2⁻¹⁴⁵N_i and κ¹_i ≥ N_i. The terms j = i of the first two products give Σ_i ≥ 2ρ¹_iκ¹_i ≥ 2⁻¹⁴⁴N_i². So N_i ≤ 2⁷²z.
   - By the bound from above in `error_bound` each of the four numbers with index i is at most 1.01N_i, so n·(their sum) ≤ 2²²·5·2⁷²z ≤ 2⁹⁷z.
   - Σ_i ≥ 2⁻¹⁰⁴b(M)_ii, so the rounded root of the high word of M_ii is at most 2⁵³z. With `norm`_i ≤ N_i the number v_i under `pow2_exponent` is at most 2⁷²z. Then w_i ≤ 2v_i, or w_i = 1 if v_i ≤ 2⁻¹⁵⁰. So w_i ≤ 1 + 2⁷³z.

   So the bracket is at most (1 + 2⁷³z)(2⁹⁷z + 6) + 3 ≤ 2⁹⁸z + 9 + 2¹⁷⁰z². As 1 < 2³⁰⁰z, this is at most (2³⁹⁸ + 9·2⁶⁰⁰ + 2¹⁷⁰)z² ≤ 2⁶⁰⁴Σ_i. Hence L_i ≤ 2⁻⁴⁷⁰Σ_i, and shift_i ≥ H_i ≥ Σ_i.

Without E the terms with E are absent. (The constants were computed once with exact fractions.)

**Used by.** `cells/elimination.py:485`.

**Lean.** `gram_lower_bound.contract`. It assumes: n < 2²²; m < 2³¹; both imaginary words of the diagonal of E are 0; no kernel of the call reports; the words of M′ in the lower triangle are finite; the facts on the card library of the old proofs; the two halves of `frexp` (L11); and that `clamp` (449) hands on "not a number" (`hL6`; `Assumptions.md`, section 8, L6). The proof on this page does not need L6 (Why, step 1); the contract has it because the supporting theorem that it uses reads a finite result of `clamp` back to a finite argument. Nothing is assumed of the size of the words of A or E. The error of one subtraction, which this page takes from `product_of_integers`, is taken there from the contract of `crt_finish` (`arith/kernels/residue_product.lean`), which has no limit on the size of the words that are added. The other steps are the supporting theorems on them. For the loss by underflow they need that the square of a column norm is small against Σ_i; this comes from the diagonal term of the joint inequality of `error_bound`, which is at least 2⁻¹⁴⁵·`norm`_i².

**Open.** Nothing.

## `form_below_ball` (lines 455-480)

**Assumes.**
- X is Hermitian, and in the lower triangle the ball (h, l, r) encloses it (`Audit/Common/Words.md`, section 2). For M′ ≤ X only |X_ij − (h_ij + l_ij)| ≤ r_ij is used; that l is small is used only for the size of the low words below. *Caller: `cells/elimination.py:197` (the matrix after the elimination of the inner unknowns), `:394` (a block of the same), `:533` (one matrix of the batch S0), `cells/block_zero.py:243` (the product of `congruence_pair`). Each of these sections must conclude it.*
- The weights have one number for each row. *Caller: they are made from the diagonal of the same matrix, `cells/elimination.py:198, 393, 532`, `cells/block_zero.py:242`.*
- `clamp` with a lower limit (477) hands on "not a number". *Specification: `Assumptions.md`, section 8, L6; source of PyTorch 2.9.1.* All four callers rely on it: if `clamp` gave the limit instead, a radius that is not a number would pass the test at 478, and no later line looks at the radii.
- In Lean only: 2^(e−1) ≤ v for the result e of `pow2_exponent` (L11). The claims below do not need it, since any power of two serves as a scale; `form_below_ball.contract` has it as the hypothesis `hL11`, because the supporting theorem that it uses is stated for this exponent.

Nothing is assumed of the values of the weights. The order is below 2³¹ by memory (`abs_sums`); in Lean n + 256 < 2³². That all radii in the lower triangle are finite is tested at 478: an infinite radius makes the row sum infinite or not a number, and a radius that is not a number makes it not a number. The second case passes through `clamp` before the test.

**Concludes.** Outputs: a pair of matrices (h′, l′), whose lower triangle gives M′; a number, only for information. **Also the ball itself changes:** if its matrices h and l are stored without gaps, the function works in these arrays. The callers do not use the ball's h and l afterwards: `cells/elimination.py:196-199` keeps only the array of the radii, `:394` is the last use of F, `:534` gives a copy, `cells/block_zero.py:243` is the last line. That F belongs to this caller alone is needed before this call already, because F is changed in place at `cells/elimination.py:193, 369`.

If the words of M′ in the lower triangle are finite:
- M′ ≤ X, for every Hermitian X that the ball encloses;
- the diagonal of M′ is real, with |l′| ≤ u|h′|; both its imaginary words are 0 (465, 466; `add_to_diagonal` changes only the real parts). Outside the diagonal the words are those of the ball;
- so |l′| ≤ 2u|h′| in the whole lower triangle, since "small" in `Words.md` implies it. Outside the diagonal |l′| ≤ u|h′| can fail near 0, where the radius had paid for an excess. The radius is not part of the output. `cells/elimination.py:207, 230` make balls with radius 0 from this pair, so they may use only 2u.

*An infinite word of h or l is not reported here,* because the radius may be finite all the same. It is refused later: by `eliminate_front` (386) after `cells/elimination.py:204` and `:533`; by the test at `cells/elimination.py:247` after the elimination of the multipliers. After `:394` the pair goes into `gram_lower_bound` as E, and there a bad word stays bad in M′, so `eliminate_front` (386) refuses it too. For `cells/block_zero.py:243` see `congruence_pair` on the page of `cells/block_zero.py`, conclusion 5: outside the diagonal a finite radius there excludes it, and on the diagonal later tests refuse it.

*If the call fails* (478), only the imaginary part of the ball's diagonal may have changed. The failure is caught at `cells/block_leaves.py:304, 339, 378, 394`, and the ball is not read again: in all four calls it is a matrix of the call that failed.

`weights`: all calls give (0, v), so that all scales come from v; both cases are covered. `n_add` is 1, 0, 2 and 0 in the four calls. It adds w_i·Σ_j 8u²·`n_add`·b_ij/w_j to the shift. No caller's claim was found that needs this.

**Computes.** The centre of the ball, lowered on the diagonal. Scales w_i = 2^{e_i}. s_i = Σ_j r_ij/w_j with `abs_sums`. shift_i = max(2⁻⁶⁰⁰, RN(SF²·w_i·(s_i + 8u²·`n_add`·Σ_j b_ij/w_j))). Test: every shift is finite (478). The imaginary part of the diagonal is set to 0, and shift_i is taken off with `add_to_diagonal`.

**Why.** X_ii is real, so setting the imaginary part to 0 does not enlarge |X_ii − h_ii − l_ii|. Let c = h + l. Then |x\*(X − c)x| ≤ Σ_ij r_ij|x_i||x_j| ≤ Σ_i |x_i|²·w_i·Σ_j r_ij/w_j, by 2|x_i||x_j| ≤ (w_i/w_j)|x_i|² + (w_j/w_i)|x_j|². The sums s_i are rounded upwards, the factor SF² pays for the few roundings to nearest, and a product below 2⁻¹⁰²² is replaced by 2⁻⁶⁰⁰. So shift_i ≥ w_i·Σ_j r_ij/w_j, and `add_to_diagonal` takes off at least shift_i.

**Used by.** `cells/block_zero.py:243`; `cells/elimination.py:197, 394, 533`.

**Open.** Nothing.

## Other functions

| function | lines | what it is |
|---|---|---|
| `_is_complex` | 26-27 | glue: 1 for a complex matrix, else 0 |
| `_ceil_div` | 30-31 | glue: quotient of whole numbers, rounded up |
| `extend_add` | 79-83 | never called; `elimination/` has its own kernel of this name |
| `matvec_check` | 86-97 | a check that can only refuse: adds ±M·v to a vector y, for the test with random vectors (409); it writes only y and its own work array, and no claim rests on it |
| `FrontReport.__getattr__` | 108-112 | glue: reads an entry of the report by its name |
| `_Front.rows_per_pass` | 141-142 | glue: number of rows of one strip, a multiple of 256 and at least 256 |
| `_Front.integers` | 150-151 | part of `_Front.update` and `_Front.columns`: calls `to_integers` for a block of the matrix |
| `eliminate_front.rescale` | 286-287 | part of `eliminate_front`: calls `scale_pow2` |
| `gram_lower_bound.weighted` | 443-444 | part of `gram_lower_bound`: the sum T(q) |
