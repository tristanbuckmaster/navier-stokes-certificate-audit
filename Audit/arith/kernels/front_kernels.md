# arith/kernels/front_kernels.cuh

Programs for the graphics card (kernels) that serve the elimination of one Hermitian matrix. An entry is stored as a pair of doubles (h, l) and stands for the exact number h + l; a complex entry has one pair for each of its two parts.
Four things on this page carry a claim: sums of moduli, rounded upwards; a number added to the diagonal, rounded downwards; multiplication by powers of two; the list of raised pivots.
Their results go to `arith/front.py`, `elimination/factor.py`, `elimination/numeric.py`, `elimination/stored_forms.py`, `cells/block_zero.py` and `cells/elimination.py`.
Everything else proposes a triangular factor with its inverse, or tests a finished elimination with a random vector. Nothing is claimed for it; the table at the end names the test that decides.
**Notation.** u = 2^-53. Ω is the largest double. RN, RU, RD mean rounding to nearest, upwards, downwards. NaN is "not a number". "Not finite" means +∞, −∞ or NaN.
**Time.** A call only starts a kernel. The kernel runs later, in order, on the stream of the caller. "After the call" means: when this work is done. Python may give up an array right after the start (weights, exponents, `work`); its content still stays until the kernel has run. *Specification: `Audit/Common/Assumptions.md`, section 8, N1.*
**Size.** All matrices have fewer than 2^30 rows and columns, so the 32-bit indices are right. *Memory:* they are square, or parts of a square matrix on the card, and order 2^20 already needs 8·2^40 = 2^43 bytes. In `elimination/factor.py` two calls get parts of a front that is not on the card as a whole: `:293` has at most 16,384 rows (`:38`, `:281`) and at most as many columns as one square tile on the card (`:865`); `:925` has k columns, and a k × 32 matrix lies on the card at the same time (`:864`), 2^38 bytes for k = 2^30.

## `add_rd` (lines 16-16)

**Assumes.** Nothing about x and y. The operation of the card is rounding downwards as in IEEE 754. *Specification: CUDA, sum of two doubles rounded towards −∞.*

**Concludes.** The only output is the returned number r = RD(x+y).
- If r is finite, then x and y are finite and r ≤ x + y.
- If x or y is not finite, r is not finite.
- If x + y > Ω, then r = Ω. This is still ≤ x + y. If x + y < −Ω, then r = −∞.

**Computes.** The largest double that is ≤ x + y. Sums of doubles have no loss near 0.

**Why.** This is the definition of rounding downwards.

**Used by.** `diag_add_kernel`, line 536. No other place.

**Open.** Nothing.

## `cholesky_block_kernel` (lines 170-263)

This kernel makes a proposal (see the table). It has a section only for one property, on which `arith/front.py` relies: the list of raised pivots is complete.

**Assumes.**
- The counter is 0 and both lists are filled with 0 before the first block of a matrix. Nothing else writes to them. *Caller: `_Front.__init__`, `arith/front.py:135-137`, for the call at `:197`. For the call at `elimination/factor.py:184` only the counter is read; it is set to 0 at `:183`.*
- Both lists have `max_raised` places. *Caller: `arith/front.py:136-137` with `:200`; `elimination/factor.py:152-153` with `:188`.*
- The diagonal blocks of one matrix are treated one after the other. *Caller: `cholesky_candidate`, lines 371-380; each launch is one block of threads. Specification: CUDA runs the work of one stream in order, and an atomic addition returns the old value.*
- The number of columns `n_real` of a diagonal block is at most `NB`: the block has 8·`NB` threads, one row for eight of them. *Caller: `cholesky_candidate`, line 372, with the launch at line 376.*

**Concludes.** Outputs: the block of the proposed factor L, the block of its proposed inverse T, the counter, the list of indices, the list of amounts. Nothing is claimed about L and T. No other array is changed.
- For each column j whose pivot d_j is not above the threshold, also if d_j is NaN, the counter grows by exactly 1. No other column changes it.
- If its old value s is below `max_raised`, place s of the lists gets the index of the column in the whole matrix and the amount RN(1/4 − d_j). No other place changes. If s ≥ `max_raised`, the report is only counted.
- So a place at or above the counter still holds 0. In particular: if the counter is 0, all amounts are 0.

**Computes.** d_j is the high word of the diagonal entry (j, j) after columns 0 to j−1 have been subtracted. A pivot that fails the test d_j > threshold is raised to about 1/4.

**Why.** Only thread 0 writes to the counter and the lists, once for each failing column (lines 212-220). The atomic addition gives every report its own place. The places are used in the order 0, 1, 2, ..., so a place at or above the counter was never written.

**Used by.** `cholesky_candidate`, line 376, started by `fk_cholesky_candidate`, lines 423 and 426.
- `_Front.diagonal_block`, `arith/front.py:197`. It adds the listed amounts to the diagonal (`:205-210`), and `eliminate_front` returns the counter (`:309-313`, `:398`). The cells accept a result only if the counter is 0: `cells/block_leaves.py:375`, `cells/block_zero.py:417`, `cells/elimination.py:539`. With a counter 0 and an amount other than 0 the matrix would have been raised and nobody would know. The third conclusion excludes this. More reports than places stop the call (`arith/front.py:310`).
- `TileElimination.candidate_factor`, `elimination/factor.py:184`. The counter only chooses between two proposals (`:248-250`).

**Open.** Nothing.

## `abs_sums_kernel` (lines 439-485)

It treats one tile of 64 rows and 256 columns in each block of threads, and stores one partial sum for each row and one for each column of the tile.

**Words.** z_ij is the entry (i, j). b_ij is the sum of the moduli of all its words: |h| + |l|, for complex entries |Re h| + |Im h| + |Re l| + |Im l|. Without low words the terms with l are left out. So b_ij ≥ |z_ij|. The weights are v_i for rows and w_j for columns; a list that is not given means 1. S is the set of the entries that count: all (i, j), or, if `lower` is 1, those with j ≤ i + d, where d is the shift `dshift`.

**Assumes.**
- The words of entry (i, j) stand at i·ld + j, or at 2(i·ld + j) and the next place for complex numbers; the low words are laid out in the same way. *Caller: `abs_sums`, `arith/front.py:41` tests unit stride in a row and equal strides of both words; `:45` hands over the row stride.*
- There are ⌈n_c/256⌉ × ⌈n_r/64⌉ blocks with 256 threads each, for n_r rows and n_c columns. *Caller: `fk_abs_sums`, lines 504-514.*
- Each weight is ≥ 0, or +∞, or NaN. It is not negative. *Caller: see `fk_abs_sums`.*
- Exchange between threads, the shared array and the barrier work as documented. *Specification: CUDA.* The upward sum over 32 threads is `warp_sum_ru` of `arith/kernels/exact_arith.cuh`. It needs numbers that are ≥ 0, or +∞, or NaN; this holds here because a modulus is multiplied by a weight. It needs all 32 threads in each call; this holds because all threads of a block run through the same rows.
- `part_r` and `part_c` overlap neither each other nor the entries in S and the weights. *Caller: `fk_abs_sums`, lines 506-507: both lie in `work`, one behind the other.*
- The shift d satisfies d + n_r + 64 ≤ 2^31, so that the row numbers with d added stay 32-bit numbers. *All calls have d = 0.*

**Concludes.** Outputs: the arrays `part_r` and `part_c`. No other word is changed. Let A be the number of the tile in the direction of the columns, B in the direction of the rows. Every place is written, by exactly one thread, also for tiles that are skipped.
- P(A, i), at A·n_r + i, is ≥ 0, or +∞, or NaN. If it is finite, it is ≥ the sum of b_ij w_j over the j with 256A ≤ j < 256(A+1) and (i, j) in S.
- Q(B, j), at B·n_c + j, is ≥ 0, or +∞, or NaN. If it is finite, it is ≥ the sum of b_ij v_i over the i with 64B ≤ i < 64(B+1) and (i, j) in S. If `lower` is 1, the entries with j = i + d are left out in Q, so that they count once and not twice.
- If one of these numbers is finite, all words and weights in its sum are finite.
- Entries outside S are not read.
- Covered: real and complex, with and without low words, with and without weights, `lower` 0 and 1, every d that the assumption above allows.

**Computes.** a_ij = RU(RU(RU(|Re h| + |Im h|) + |Re l|) + |Im l|), or 0 outside S. Down a column: c ← RU(a_ij v_i + c), starting with 0. Along a row: the numbers RU(a_ij w_j) are added upwards over 32 threads, then over the 8 groups of threads.

**Why.** All terms are ≥ 0, or +∞, or NaN. Rounding upwards never goes below the exact sum or product, also not for very small numbers. As −∞ never occurs, a number that is not finite stays not finite. A tile is skipped only if its first column is larger than its last row plus d; then it has no entry in S. For a negative right side the unsigned comparison only skips less.

**Used by.** `fk_abs_sums`, lines 510 and 513.

**Open.** Nothing.

## `sum_parts_ru_kernel` (lines 488-497)

**Assumes.**
- The m partial sums and the old number in `out` are ≥ 0, or +∞, or NaN. *Caller: `fk_abs_sums`, lines 515-516. The partial sums have this by the contract of `abs_sums_kernel`; for the old numbers see `fk_abs_sums`.*
- The work before it on the same stream is done. *Specification: CUDA runs the work of one stream in order.*
- There are ⌈length/128⌉ blocks of 128 threads, so each place has a thread. *Caller: lines 515-516.*
- `part_a` and `out` do not overlap. *Caller: `fk_abs_sums`: the parts lie in `work`, which is apart from R and C.*

**Concludes.** Output: the array `out`, places 0 to length − 1, each written by one thread. Nothing else is changed. The new number is ≥ 0, or +∞, or NaN. If it is finite, then the old number and all m parts are finite, and it is ≥ their exact sum.

**Computes.** s ← RU(s + part_a) for a = 0, ..., m−1, starting with the old number.

**Why.** Rounding upwards never goes below the exact sum, and without −∞ a number that is not finite stays not finite.

**Used by.** `fk_abs_sums`, line 515 for the rows and line 516 for the columns.

**Open.** Nothing.

## `fk_abs_sums` (lines 499-518)

It starts the two kernels above. With b_ij, v_i, w_j as there, it adds upper bounds of all weighted row sums and column sums to two vectors R and C.

**Assumes.**
- Layout of the matrix as in `abs_sums_kernel`. *Caller: `abs_sums`, `arith/front.py:41-46`.*
- Each weight is ≥ 0, or +∞, or NaN. *Caller:*
  - *`arith/front.py:439, 441, 474, 476` and `cells/elimination.py:243, 244`: powers of two from `exact_pow2` (`arith/residue_product.py:321-329`), which gives a number ≥ 0 or +∞ for every exponent.*
  - *`cells/block_zero.py:180, 182`: 1/w for powers of two w from `column_weights_of` (`:64-66`, range tested at `:60`, raised to at least 2^-8 at `:457`).*
  - *No weights: `arith/front.py:213, 295, 362, 363`, and `:235`, because the only call of `panel` hands over none (`:250`); `elimination/factor.py:266, 293, 1210, 1245, 1246`.*
- The weights, R and C are arrays of doubles without gaps, with one place for each row or column. The program does not test this. *Caller: R and C are rows, or slices of rows, of the arrays named in the next item. The weights are new results of `exact_pow2` or of 1/w.*
- R and C are ≥ 0, or +∞, or NaN before the call. *Caller: they start with 0 at `arith/front.py:133, 438, 473`, `elimination/factor.py:685, 686, 837, 928, 1203`, `cells/block_zero.py:177, 178`, `cells/elimination.py:242`. After that only this function changes them, and sums of numbers ≥ 0 (`arith/front.py:315`, `elimination/factor.py:841, 951`).*
- `work` has ⌈n_c/256⌉·n_r + ⌈n_r/64⌉·n_c places, and no other work uses them before both kernels have run. *Caller: `arith/front.py:42-43` makes it with this size on the same stream. For the time after the start see the top of the page.*
- R and C do not overlap the matrix, the weights or `work`. R and C may be the same vector or overlap. *Caller: separate arrays at the lines above.*
- `work` does not overlap the matrix or the weights. *Caller: `abs_sums`, `arith/front.py:42-43`, makes it as a new array.*
- The shift d satisfies d + n_r + 64 ≤ 2^31, as in `abs_sums_kernel`. *All calls have d = 0.*

**Concludes.** Outputs: R and C, the array `work` (overwritten), the returned code. New values are marked with a prime. What is said here of R' and C' holds if the code is 0; for the first two starts this needs N2 (`Assumptions.md`, section 8). After a refused start nothing is claimed of them. A new number is ≥ 0, or +∞, or NaN. If it is not finite, it claims nothing. If it is finite, all words and weights in its sum are finite, and:
- **whole matrix** (`lower` = 0): R'_i ≥ R_i + Σ_j b_ij w_j and C'_j ≥ C_j + Σ_i b_ij v_i;
- **lower triangle** (`lower` = 1, d = 0): R'_i ≥ R_i + Σ_{j≤i} b_ij w_j and C'_j ≥ C_j + Σ_{i>j} b_ij v_i;
- **lower triangle of a square matrix, R and C the same vector, v = w**: R'_i ≥ R_i + Σ_{j≤i} b_ij w_j + Σ_{j>i} b_ji w_j. This is a bound of the full row sum of the Hermitian matrix with this lower triangle. The diagonal counts once.
- The code is 0 or 1. It is 1 if a start was refused (*test: `arith/kernels/residue_product.cu:33-42`; it is made once, after the three starts, so it needs `Assumptions.md`, section 8, N2: a later successful start does not delete the error of an earlier one; CUDA Programming Guide 12.6 to 13.0, "Error Checking"*), for example for an empty matrix or for more than 65,535·64 = 4,194,240 rows. Then `ensure_ok` (`arith/front.py:44`) raises an error and `abs_sums` gives no result. R could be half updated then, but it is not used again: the error ends the elimination or the step that called, and a new try makes new vectors (lines above). The code can also be 1 although all three kernels were started, if an error of an earlier call had not been collected (N2, first sentence). Then nothing is used either.

**Computes.** The partial sums of `abs_sums_kernel`, then R'_i = RU(... RU(RU(R_i + P(0,i)) + P(1,i)) ...), and in the same way C'_j from the Q(B, j).

**Why.** Each entry lies in exactly one tile. The part for the rows takes the first ⌈n_c/256⌉·n_r places of `work` and the part for the columns the rest, so nothing overlaps. The rows are added before the columns are begun. So, if R and C are the same vector, the second sum starts with the result of the first. The rest is the contract of the two kernels.

Without weights the sums are also not much larger than the exact ones. Let the code be 0, and let an old number, if finite, be at most (1 + 2⁻⁵²)^a times its exact value S. Then a new row sum, if finite, is at most (1 + 2⁻⁵²)^(max(a, 16) + ⌈n_c/256⌉) times (S + the exact sum over the entries of the row that count). For a column sum the exponent is max(a, 67) + ⌈n_r/64⌉. In a lower triangle only the entries on and below the diagonal count, and a column sum leaves out the diagonal. With one vector for both, the second rule is applied after the first. Lean: `fk_abs_sums.upper` in `Audit/Common/AbsSumsUpper.lean`.

**Used by.** `abs_sums`, `arith/front.py:44`. Its calls:
- `arith/front.py:213, 235` (remainders of the elimination), `:295, 362, 363` (size of the matrix), `:439, 441, 474, 476` (amounts for the diagonal);
- `elimination/factor.py:266, 293, 1210, 1245, 1246`;
- `cells/block_zero.py:180, 182`;
- `cells/elimination.py:243, 244`.

At `arith/front.py:213, 235` and `elimination/factor.py:266, 293` only the high words of the remainder are handed over. The bound is then one for the high words; the caller has to add the part for the low words.

**Open.** Nothing.

## `diag_add_kernel` (lines 524-538)

It adds σv_i to the diagonal entry number i, with σ = +1 or −1, so that the stored pair is never above the exact sum.

**Assumes.**
- The diagonal entries stand at the places i·ld of both arrays, i < n, and the two arrays do not overlap. *Caller: `add_to_diagonal`, `arith/front.py:52-55`. Its formula for ld is right if a row has unit stride and both words have equal strides. It does not test this; its callers supply it:*
  - *tested at `arith/front.py:275-277` for the calls `:210, 294, 413`, and at `elimination/factor.py:1189` for `:1209, 1297`;*
  - *arrays made in this layout: `arith/front.py:433` for `:451`, `:462` for `:479`; `elimination/numeric.py:235` for `:249`; `cells/block_zero.py:447` for `:194`; `cells/elimination.py:197` for `:248`, `:485` for `:488`.*
  - *`PackedFront.diag_shift`, `elimination/factor.py:729-733`, hands over copies of the diagonal and their stride.*
- v is one number for all i, or a list of n doubles without gaps. *Caller: one number at `arith/front.py:294` and `elimination/factor.py:1209`. At all other calls the list is a piece of a vector (`arith/front.py:210`), or a new result, or made without gaps by the call itself.*
- σ is +1 or −1. *Caller: the constant +1 at `arith/front.py:210`, the constant −1 at all other calls; `elimination/factor.py:796, 1062` hand −1 to `:733`.*
- There are ⌈n/128⌉ blocks of 128 threads. *Caller: `fk_diag_add`, line 543.*
- Different i have different places, so ld is not 0. *Caller: at `arith/front.py:52-55` the step is the row stride plus 1, times the numbers per entry; at `elimination/factor.py:732` it is 1 or 2.*
- The list v does not overlap the words of the diagonal entries. *Caller: by reading, at the calls named below the list is a vector of its own and no part of the matrix.*

Nothing is assumed about the size or the sign of h, l and v.

**Concludes.** Outputs: the two words of the n diagonal entries, for complex matrices those of the real part. The imaginary words and all other entries are unchanged. Let (h', l') be the new pair. If l' is finite, then h, l, v_i and h' are finite, and
- h' + l' ≤ h + l + σv_i;
- |l'| ≤ u|h'|;
- if v_i = 0, then h' + l' = h + l.

If h, l or v_i is not finite, or if one of the two exact sums overflows, l' is not finite. (If l + e > Ω, rounding downwards gives l₁ = Ω, and the inequality still holds.)

The kernel reports nothing. So a caller that tests only the high word needs this too:
- if |l| ≤ 2^1000 and h' is finite, then l' is finite. If h is finite, |l| ≤ u|h| is enough for |l| ≤ 2^1000.

How far h' + l' lies below the exact sum is not said. No caller needs it: all use the new matrix as a lower bound.

**Computes.** s + e = h + σv_i without error; l₁ = RD(l + e); h' + l' = s + l₁ without error.

**Why.** Suppose that l' is finite. By the contract of `sum_exact`, s and l₁ are finite and the last sum has no error. A finite l₁ needs finite l and e, and a finite e needs finite h and v_i; then the first sum has no error either. So h' + l' = s + l₁ ≤ s + e + l = h + l + σv_i. The rest of an exact sum is at most u times its high word. For v_i = 0 we have s = h, e = 0 and l₁ = l.
Last claim: a finite h' = RN(s + l₁) needs finite s and l₁, hence a finite e. So |e| ≤ u|s| < 2^971, and |l₁| ≤ 2^1001 < Ω. By conclusion 3 of `sum_exact` l' is finite.

**Used by.** `fk_diag_add`, line 543, called at two places:
- `add_to_diagonal`, `arith/front.py:53`. Its calls: `arith/front.py:210, 294, 413, 451, 479`, `elimination/factor.py:1209, 1297`, `elimination/numeric.py:249`, `cells/block_zero.py:194`, `cells/elimination.py:248, 488`.
- `PackedFront.diag_shift`, `elimination/factor.py:732`, from `:796, 1062`.

The sign +1 occurs only for raised pivots. In the cells the counter must be 0 (see `cholesky_block_kernel`); then v = 0 and the exact values do not change.

**Open.** Nothing.

## `scale_pow2_kernel` (lines 601-633)

It multiplies the entry (i, j) by 2^E, E = a_i + b_j, for two lists a and b of whole numbers. A list that is not given means 0. If digits get lost where this is not allowed, it sets bit 4 of the fault word.

**Assumes.**
- The words of entry (i, j) stand at i·ld + j, or at 2(i·ld + j) and the next place for complex numbers, in two arrays that do not overlap. There is one block of threads for each row and ⌈n_c/256⌉ blocks for the columns. *Caller: `fk_scale_pow2`, lines 639-647, refuses more than 65,535 rows; `scale_pow2`, `arith/front.py:65-76`, sends at most 32,768 at a time. Unit stride in a row is tested at `arith/front.py:275-277` and `elimination/factor.py:1189`, and follows from the way the arrays are made at `elimination/factor.py:596` for `:925`. For `elimination/stored_forms.py:482` the arrays come from the calls of `pack_form` at `elimination/numeric.py:296, 339`, `elimination/block.py:343` and `assembly/final_system.py:568`.*
- Different entries have different places, for example ld ≥ n_c. *Caller: by reading, each array that is handed over is a matrix, or a block of one, with its own storage for each entry, not a repeated view. `scale_pow2` does not test this.*
- The lists a and b hold 32-bit whole numbers without gaps, one for each row or column. The program does not test this; 64-bit numbers would be read wrongly. *Caller: they come from `pow2_exponent`, which gives this type, and keep it: `arith/front.py:290-293, 353-361, 415`, `elimination/factor.py:922-925, 1196-1202, 1237-1244`, `elimination/stored_forms.py:474-482` (with `:82-86`). The option `exp2_given` (`arith/front.py:358`) would bring a foreign list; no call uses it.*
- The sum a_i + b_j does not leave the 32-bit numbers. *Caller: the exponents come from `pow2_exponent`, `arith/front.py:100-102`, which gives −149 to 1024 for finite numbers and 0 for NaN; small whole numbers are added. For +∞ the exponent is 0 (`Assumptions.md`, section 8, L11; the program tests it at `arith/float_checks.py:89-93, 177`). Without this fact a sum outside the range would still set the fault bit: at `arith/front.py:293` and `elimination/factor.py:1202` the infinite diagonal entry itself is reported (the list `weights2` at `arith/front.py:292` is made from the same diagonal: `cells/block_leaves.py:373`, `cells/block_zero.py:414`, `cells/elimination.py:535`); the exponents of `elimination/factor.py:925` are used alone; the exponents of `arith/front.py:360` and `elimination/factor.py:1243` are used alone one line earlier, where |E| > 900 is reported; at `elimination/stored_forms.py:482` the test of `elimination/kernels/factor.cu:130` refuses too large entries.*
- The fault word is read when this work is done and before the result is used, and the bit is not lost before. *Caller:*
  - *`arith/front.py:293, 359, 360` are read at `:405`, and `:416` at `:417`. In the cells all kernels run on one stream; the second stream (`cells/block_leaves.py:277`, used at `:87-99`) only copies to the host.*
  - *`elimination/factor.py:925` is read at `:969`. The kernel runs on the main stream. The side streams (`:677`) set bits of the same word at the same time, but only by atomic operations. No line of `elimination/` changes this word in separate steps while they work (`Audit/Common/Assumptions.md`, section 8, N27 (e)). So a report of this kernel is not lost.*
  - *`elimination/factor.py:1202, 1242, 1243` are read at `:1291`, and `elimination/stored_forms.py:482` at `:523`. No side stream sets or changes the word there. The reading threads of `elimination/block.py:277-312` may work at the same time on streams of their own, but they only copy leaves and unfold triangles (`:42-72`).*

**Concludes.** Outputs: the words of all entries i < n_r, j < n_c, with `lower` = 1 only those with j ≤ i; and the fault word, in which bit 4 may be set and nothing is ever cleared. All other entries are unchanged and not read. If this call does not set bit 4, then for each of these entries |E| ≤ 900, and each word x is replaced by y = RN(x·2^E), where
- for the **high words**, x is finite and |y| < 10^300 (the double nearest to it);
- if x is finite, y is finite, and either y = x·2^E, or `strict` = 0, −400 ≤ E < 0, |y| ≤ 2^-1022 and |y − x·2^E| ≤ 2^-1075;
- a pair with |l| ≤ u|h| becomes a pair with |l'| ≤ 2u|h'|, and if |h'| ≥ 2^-969, even |l'| ≤ u|h'|;
- a **low word** that is not finite stays not finite, and **this need not be reported**: ±∞ never sets the bit, NaN only if `strict` = 1 or E < −400.

If the bit is set, nothing is claimed. An entry with |E| > 900 is then unchanged.

*Options.* `strict` = 1 is covered; then y = x·2^E always. No call uses it, because nobody changes `tolerate_underflow` (`arith/front.py:58, 261`).

*Low words that are not finite.* By reading, each caller notices them at another place. After `arith/front.py:293, 359, 360` and `elimination/factor.py:1202, 1242, 1243` the low words enter the sums at `arith/front.py:295, 362, 363` and `elimination/factor.py:1210, 1245, 1246`, which must be finite (`arith/front.py:386, 406`, `elimination/factor.py:1292`). After `elimination/factor.py:925` they enter the remainders, tested at `:1148`. After `elimination/stored_forms.py:482` they are tested at `elimination/kernels/factor.cu:130`. At `arith/front.py:416` no sum follows, but none is needed: the pairs come from the last subtraction (`arith/front.py:369`; contract of `crt_entries` in `arith/kernels/residue_product.cu`: if the high word is finite, the low word is finite and at most u times it) and on the diagonal then from `diag_add_kernel` (last conclusion there). So a low word that is not finite has a high word that is not finite, and this sets the bit.

**Computes.** f = 2^E and g = 2^-E exactly; y = RN(xf). The word counts as damaged if RN(yg) ≠ x. A damaged word sets the bit if `strict` = 1, or E < −400, or |y| is above the double nearest to 10^-290. A high word also sets it if |y| < 10^300 fails, so also for NaN.

**Why.** As |E| ≤ 900, f and g are doubles.
- E ≥ 0: x·2^E is a multiple of 2^-1074 with at most 53 digits, so y = x·2^E unless it overflows. Then y = ±∞, RN(yg) ≠ x, and the bit is set.
- E < 0 and y ≠ x·2^E: then |y| ≤ 2^-1022, y is a multiple of 2^-1074, and the error is at most 2^-1075. So y·2^-E is a double other than x, and the word counts as damaged. Without the bit, `strict` = 0 and E ≥ −400.
- Pairs: let η = 2^-1074, |h'| = Mη, |l'| = mη. Then |l·2^E| ≤ u|h·2^E| ≤ u(M + 1/2)η. If m = 1, then |l·2^E| > η/2 (a tie goes to 0), so M ≥ 2^52 and m ≤ 2uM. If m ≥ 2, then u(M + 1/2) ≥ m − 1/2, so 2uM ≥ 2m − 1 − u ≥ m.
- Pairs with |h'| ≥ 2^-969: then h' = h·2^E exactly, and u|h'| ≥ 2^-1022 is a double. So |l·2^E| ≤ u|h'|, and rounding keeps the order: |l'| ≤ u|h'|.

**Used by.** `fk_scale_pow2`, lines 643 and 646, called by `scale_pow2`, `arith/front.py:71, 74`. Its calls:
- `arith/front.py:287`, from `:293, 359, 360, 416`;
- `elimination/factor.py:925, 1202, 1242, 1243`; also `:1299`, which is not reached, because the only call of `eliminate_front_dense` switches it off (`elimination/numeric.py:324`);
- `elimination/stored_forms.py:482`.

Each caller has to pay the loss of at most 2^-1075 for each word. At `arith/front.py:416` the scaling comes after the last amount was subtracted (`:413`), so the spare part of that amount has to cover it. For rows from 32,768 on, `arith/front.py:69-72` also scales entries above the diagonal; this can only cause a needless report.

**Open.** Nothing.

## Other functions

**Proposals.** Their results are used only as a guess for a factor L and its inverse. They write only to their result arrays and to a copy of the matrix (`arith/front.py:191-193`, `elimination/factor.py:180-182`). What decides is the remainder "matrix minus L·L*", formed from whole numbers and bounded: `arith/front.py:212-213, 234-236` with the test `:385-386, 406`; `elimination/factor.py:265-266, 292-293` with the test `:1148` or `:1292`. A NaN fails these tests.

**Vector test.** A finished elimination is multiplied with a random vector. The functions write only to the result vector and their own work arrays. The test (`arith/front.py:390, 409`, `elimination/factor.py:1141, 1151` and `:1282, 1294`) can only refuse, also for NaN. No claim rests on a pass.

| function, lines | kind | remark |
|---|---|---|
| `entry_zero` 31-37 | part of both | the entry 0 |
| `load_entry` 40-46, `store_entry` 49-55 | part of both | read and write the words of one entry, no rounding |
| `pair_neg` 57 | part of both | changes the sign, no rounding |
| `product_terms` 60-64 | part of both | product of two pairs, no bound stated |
| `pair_mul` 67-74 | proposal | product, used in `cholesky_block_kernel` |
| `pair_sub_prod` 77-84 | proposal | subtracts a product, used in `entry_sub_prod` |
| `pair_add_prod_loose` 87-93 | part of both | adds a product, used in `entry_add_prod` |
| `pair_rsqrt_candidate` 97-107 | proposal | guess for 1/√d |
| `pair_accumulate` 110-116 | vector test | adds two pairs |
| `scale_entry` 120-125, `entry_sub_prod` 129-137 | proposal | the same for real or complex entries |
| `entry_add_prod` 141-149, `renormalise` 152-156 | part of both | used in `dd_gemm_kernel` and in the vector test |
| `dd_gemm_kernel` 271-340, `dd_gemm` 343-353 | proposal | product of two matrices of pairs |
| `cholesky_candidate` 360-413, `fk_cholesky_candidate` 415-429 | proposal | L and its inverse, block by block; the list of raised pivots has its contract at `cholesky_block_kernel` |
| `fk_diag_add` 540-545 | part | starts `diag_add_kernel` for all i < n; returns 0, or 1 if the start was refused, and then the caller raises an error |
| `fk_scale_pow2` 635-649 | part | starts `scale_pow2_kernel`; returns 2 for more than 65,535 rows, 1 if the start was refused, and then the caller raises an error |
| `matvec_rows_kernel` 656-688, `matvec_cols_kernel` 693-713, `matvec_sum_parts_kernel` 716-727 | vector test | matrix times vector |
| `matvec_check` 730-746, `fk_matvec_check` 748-760 | vector test | start these kernels |
| `extend_add_kernel` 553-579, `fk_extend_add` 581-593 | never called | the Python function that starts them, `arith/front.py:79`, has no caller |

The four calls of `sum_exact_ordered` in this file (lines 72, 83, 105, 223) and the call of `prod_exact` (line 62) stand in proposals and in the vector test. So their assumptions need not be shown here.
