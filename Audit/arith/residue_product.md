# arith/residue_product.py

This file multiplies two matrices of doubles on the card with an error of about 2⁻¹⁰⁵ of the result, plus the error of rounding the factors to a grid.
Each row is scaled by a power of two and rounded to integers with at most 124 bits.
The integer matrix product is exact: it is formed modulo 12 to 31 small numbers p ≤ 256, and the Chinese remainder theorem gives the integer back.
The result is a pair of doubles h + l near C + αAB\*, and a bound for the error.
The file also holds the *fault word* of the card, in which every program on the card reports a failed test.
The results go to `arith/balls.py` (products of ball matrices), `arith/front.py` and `elimination/factor.py` (eliminations), and `cells/elimination.py`.

## Words used on this page

- **Numbers.** u = 2⁻⁵³. RN rounds to nearest, RU upwards. A *pair* (h, l) of doubles stands for the exact number h + l. In a complex matrix h and l are complex. Then the real and the imaginary part count as two numbers in every sum over a row.
- **Kernel** = a program on the card. **Stream** = a queue of kernels; kernels on one stream run one after the other in the order of their start.
- **Fault word** = one 32-bit integer on the card. A kernel whose test fails sets a bit in it by an atomic operation: 1 row norm too large or not a number, 2 remainder test, 4 scaling, 8 pivot, 16 index list, stored row or inner exponent, 32 pair not normalised. A second word, `'torch'`, takes reports that Python makes; `raise_if_fault` reads every word in the table. "**No report**" means: the call has set no bit in either. A result of this file may be used only if there is no report. The caller has to read the word later with `raise_if_fault`.
- **Plan** = a list of moduli p, each with a kind, for a number of bits B. P is the product of the moduli. A modulus of kind 0, 1, 2 has 1, 2, 3 *channels*, that is, remainder matrices. For N + iN' these are: kind 0 (real matrices, N' = 0): N; kind 1: N + jN' and N − jN' with j² ≡ −1 mod p; kind 2: N, N', N + N'.
- **Row integers** = the object that `to_integers` makes from a matrix. Its fields are named there.
- The kernels `rp_row_norms`, `rp_residues`, `rp_row_rests`, `rp_crt` have their contracts on the page of `arith/kernels/residue_product.cu`. This page uses them.
- **A failed test** raises an exception, and the call returns nothing. Matrices that the call was overwriting may then be half new, and bits already set stay in the word. Four of the catches in `cells/block_leaves.py` (304, 339, 378, 394) drop the matrices of the block and call `reset_after_fault` (282-292), which clears the word. The catch at 249 does not. This is harmless: it surrounds only the lines 241-248, which choose the numbers of one block. By reading, this work (`cells/leaf_data.py:248-468`) is done on the host. It starts no kernel, so it sets no bit and leaves nothing half made on the card. The object of the block is made before, at 240; that includes `column_data` (`cells/columns.py:218-251`). A failure there is not caught at 249. `elimination/numeric.py:346` clears the words at 354 and starts the front again.

## `ceil_div` (lines 32-33)

For integers a and b ≥ 1 it returns the smallest integer ≥ a/b, exactly, in Python integers. *Callers:* all divisors are positive constants or moduli (142, 169, 182, 204, 380, 381, 399, 401, 423, 424).

## `coprime_descending` (lines 36-44)

It goes through a list of integers and keeps each one that is coprime to all kept before and to all numbers of a second list, until `count` numbers are kept. So the result is pairwise coprime and coprime to the second list. It can be shorter than `count`; nobody relies on its length. Used at import only (51-53). An own small computation gives: `REAL_MODULI` has 40 numbers from 256 down to 71; `SPLIT_MODULI` has 22 odd numbers from 241 down to 29, each with a square root of −1; `INERT_MODULI` has 18 numbers from 256 down to 127, coprime also to all of `SPLIT_MODULI`.

## `has_root_of_minus_one` (lines 47-48)

For n ≥ 1 it returns whether some x with 0 ≤ x < n has x² ≡ −1 mod n. It tries all x. Used at 52 only.

## `prefix_product` (lines 56-60)

It returns the product of the first `count` numbers of a list, as an exact Python integer; 1 for `count` = 0. Used in `choose_moduli` (72, 78) and `ModuliPlan.__init__` (133).

## `choose_moduli` (lines 63-82)

For B bits put m = 2^(B+9) + 2^(B−11). For real matrices it returns the shortest beginning of `REAL_MODULI` with product ≥ m, all of kind 0. For complex matrices it returns the first a numbers of `SPLIT_MODULI` (kind 1) and the first b of `INERT_MODULI` (kind 2) with product ≥ m and the fewest channels 2a + 3b. If the lists are too short it raises an error and there is no plan. Assumption: B ≥ 11, so that all numbers are integers. *Callers:* B is 80 (`arith/balls.py:872`), 144 (`cells/elimination.py:482`) or a sum of two numbers of bits that `to_integers` demands to be ≥ 24. The callers need only what `ModuliPlan.__init__` tests again.

## `square_root_of_minus_one` (lines 121-122)

It returns the smallest x in 0..p−1 with x² ≡ −1 mod p, and raises an error if there is none. Used at 167 only for moduli of kind 1. These come from `SPLIT_MODULI`, whose members have such an x by line 52.

## `ModuliPlan.__init__` (lines 128-147)

It makes the plan for B bits, real or complex. All steps are exact integer arithmetic. If it returns, the following has been tested:
- the moduli are pairwise coprime (135);
- there are at most 48, each ≤ 256, and P ≥ 2^(B+9) + 2^(B−11) (137-139);
- the sum of p·(number of channels of p) is < 2¹⁵ (140);
- L = max(2, ⌈(bit length of P)/38⌉) is at most 7 (142-143). So P < 2^(38L).

Fields: `bits`, `complex_`, `moduli`, `product`, `n_digits` = L, `channel_moduli` (each p once for each of its channels, in the order of the channels), `n_chan`, and two empty tables. By an own computation the tests hold for every plan that the callers name: B from 80 to 220 gives 12 to 31 moduli and 12 to 74 channels. `moduli_plan` (209) keeps each plan: two calls with equal B and equal kind return the same object, and 0 and False count as equal. The test at 419 needs this. What the callers use: two integers with the same remainders are equal if their distance is below P; and the sums of digits in `crt_tile` stay below 2⁵³.

## `ModuliPlan.digits` (lines 149-152)

For an integer w with 0 ≤ w < 2^(38L) it returns its L digits to the base 2³⁸, lowest first, as doubles. Each digit is an integer < 2³⁸, so nothing is rounded. *Callers, all in `device_struct`:* the CRT weights (190, 192) are < P, and P itself (194) has at most 38L bits, by the choice of L at 142.

## `ModuliPlan.device_struct` (lines 154-199)

It returns the constants that the kernels need, for numbers given as W words of 32 bits. All are formed in Python integers and are exact, except the three numbers in the last item. Put O = 2^(32W−1) and h_p = ⌊p/2⌋. For kind 1, j is the root of −1; else j = 0. For each p:
- ⌈2³²/p⌉, the kind, and the number of its first channel;
- the weights 256^i mod p and j·256^i mod p for the 4W bytes, one byte for each;
- offsets with these remainders mod p: −O + h_p; for the second −(1+j)O + h_p (kind 1) or −2O + h_p (else); for the third (j−1)O + h_p. The third also contains a multiple of p that is ≥ 2²⁰, so that a difference stays positive;
- the CRT weight w: w ≡ 1 mod p, w ≡ 0 modulo the other moduli, 0 ≤ w < P. For kind 1 the two stored weights are w/2 and w/(2j) modulo P, for the other kinds both are w. Stored as digits to the base 2³⁸;
- once for the plan: the digits of P, and 2^(38(L−1−y))/P for y = 0, 1, 2, rounded (0 if the exponent is negative). **All three are finite and ≥ 0**, for P ≥ 1 and the numerators are whole numbers from 0 to 2²²⁸; `crt_finish` on the page of the kernels uses this. They only guess a quotient; `crt_tile` does not rely on the guess.

Assumptions: the plan passed its tests (*test* 135-143); 1 ≤ W ≤ 4 (*callers:* W = 2 at 464 and `elimination/stored_forms.py:383`, W = 3 at `elimination/stored_forms.py:399`, W = 2, 3 or 4 at 401 because bits ≤ 124 by the test at 373). For kind 1, p is odd and j is a unit mod p, so 2 and 2j can be inverted. The layout of the structure is that of the kernels: only its size is tested (115), and by reading the fields are in the same order (`arith/kernels/residue_product.cu:18-31`). The object is kept for each W and never changed.

**In Lean.** The Lean contracts of the integer products take facts about these constants for granted (`PlanOk`, with `CrtTables`, and `EmitTables`). `arith.MatrixCallsLow.planOf_fits` (`Audit/Common/MatrixCallsLow.lean`) proves them for a Lean description of this structure (`basisOf`, `planOf`): made from the moduli that `choose_moduli(B, cx)` returns, 11 ≤ B ≤ 248, for bits ≤ 124 with 2·bits ≤ B, and W the number of words that `to_integers` takes. That the moduli which `choose_moduli` picks pass the tests of `ModuliPlan.__init__` (135-143) is in Lean (`choose_moduli.contract`, for 11 ≤ B ≤ 248).

**Checked over all plans.** `checks/moduli_plans.py PROGRAM` runs `choose_moduli`, `ModuliPlan`, `device_struct` and `channel_table` as they stand in this file, for every B = 11 .. 248, real and complex, and every W = 2, 3, 4, and compares each filled structure, read back from its C types, with every field of `PlanOk` (with `CrtTables`), of `EmitTables` and with the field `apart` of `PlanFits`, in exact integers. Result: 1428 tables, 0 failures. This is a finite check of all cases, not a trial. It covers the plans that `planOf_fits` does not reach (2·bits > B, as at `arith/front.py:223` and `elimination/factor.py:277` with bits = 110 on B = 204) and W = 2 and 3 at `elimination/stored_forms.py:383, 399`. The fields `bits_fit` and `words` of `PlanFits` speak of a call, not of a table; a product tests bits_a + bits_b ≤ B at `arith/residue_product.py:419-420`.

**Open.** Nothing. That the Lean description `planOf` is the structure of lines 154-199 is by reading; the script tests the structure itself.

## `ModuliPlan.channel_table` (lines 201-206)

It returns a table on the card with one row for each channel, in the order of `channel_moduli`: p, ⌊2³²/p⌋, and t_p = the smallest multiple of p that is ≥ 2³¹ − 256. All are exact and < 2³². What the kernels use: for an integer s with |s| ≤ 131056·2¹⁴ the number s + t_p is > 0 and < 2³², and ≡ s mod p. Indeed 131056·2¹⁴ = 2³¹ − 262144, and t_p ≤ 2³¹ − 1. Used by `modular_tile` (433) and by `elimination/stored_forms.py:364`, where 131056 is tested at 360. The table is kept for each card.

## `fault_word` (lines 228-238)

It returns the fault word of a card, an integer on the card. At the first call for a key it is made with the value 0; later calls return the same memory. The key is the card, or the pair (tag, card) for a second word; the only tag is `'torch'` (`elimination/stored_forms.py:91`). The word belongs to one process, so two processes on one card do not share it. What the callers use: a kernel that gets the address of this word sets its bits where `raise_if_fault` reads them. This holds as long as the table is not changed in between; only `private_fault_word` changes it. The function reads no value and changes none. Used at 244, 355, 388, 464; `arith/balls.py:1019`, 1146; `arith/front.py:61`, 146; `elimination/factor.py:493`; `elimination/stored_forms.py:90`, 91, 96, 139, 276, 287, 303, 382, 850.

## `private_fault_word` (lines 242-249)

While its block runs, a new word with value 0 stands in the table for the card. Afterwards, also after an exception, the old word is back with the bits it had. So reports of kernels started inside the block with `fault_word` are thrown away. The `'torch'` word is not exchanged. Assumption: nothing that the certificate rests on is computed inside. *Caller:* the only call is `elimination/factor.py:243` (243-250). There only candidates are made: a factor, its inverse, and the number of negative pivots. The factor is rounded to the grid afterwards, outside the block, and the remainder formed with these signs is computed there with its reports (259-266). The candidate inverse only gives new candidates in `panel`, which are treated in the same way (284-293). No kernel is started on a side stream inside the block. Kernels that were started earlier on side streams hold the address of the old word, so their bits are kept.

## `raise_if_fault` (lines 252-259)

**Assumes.**
- The kernels whose reports the caller wants were started before this call on the current stream, or on a stream for which the current stream waits. *Caller, by reading:* all call sites outside `elimination/` work on one stream. The second stream in `cells/block_leaves.py:277` only copies to the host (82-102). `orbit/`, `defect/`, `adjoint/`, `bounds/`, `count/`, `assembly/` make no stream. `elimination/block.py:274-302` makes streams that only copy. In `elimination/factor.py` two kinds of kernels set bits on side streams: 490-493 and, through `add_into`, 599 and 1038. The main stream waits for each of them (502, 608, 1060, 1102) before the word is read at 848, 969, 1147. The page of `elimination/factor.py` (`PackedFront.run`) has to conclude this.
- Reading a number of the card waits for all work that was started before on the current stream. *Specification: `Audit/Common/Assumptions.md`, section 3, the row on streams.*
- No bit is erased between the setting and the reading. Kernels set bits in the shared word by atomic operations. In Python the shared word is also read, changed and written back in separate steps, at `arith/balls.py:1020`, 1146 and `arith/front.py:147`. These lines run only where all kernels that set bits stand on one stream, and there this loses nothing. Where several streams work, in `elimination/factor.py`, Python reports to the `'torch'` word only (390 here; `elimination/factor.py:172`, 619-620). No kernel writes to that word, and it is changed on the main stream only. *By reading: `Audit/Common/Assumptions.md`, section 8, N27 (e).*

**Concludes.** It returns nothing or raises `ArithmeticFault` with kind `'fault_word'`. It changes at most one word.
1. If it returns, every word in the table was 0 when it was read. So no kernel named in the first assumption that was given a word of the table has set a bit since that word was last cleared. All their tests have passed.
2. If it raises, some word was not 0. This one word is set to 0. Words later in the table are not read and keep their bits. So whoever catches the exception must clear all words before going on. They do: `cells/block_leaves.py:284` and `elimination/numeric.py:354`. `elimination/factor.py:638` and `elimination/stored_forms.py:417-420` hand the exception on. The program's test of itself also catches it (`checks/selftest_stage.py:1492`, 1603, 3557, and as an error of any kind at 1756, 2590, 2670, 2683 and 2755), and no line there clears the words. After each of these catches the unit only stores its outcome or stops (after 1756 it first finishes the computation with balls and then stops, :1766-1769), and each unit is a process of its own (`driver/run.py:138`). The whole file was read for this: none of its numbers enters another stage (page `checks/selftest_stage.md`).

The words are cleared in these places only: here (256), `clear_faults` (265), `reset_flags` (`elimination/stored_forms.py:94-97`, after all streams are finished). A report from before such a place says nothing afterwards.

**Computes.** For each word in the table, in the order in which the words were made: its value v; if v ≠ 0, the word becomes 0 and the exception is raised.

**Why.** Conclusion 1 follows from the three assumptions: a bit that was set and not erased makes v ≠ 0. Conclusion 2 is read from the code.

**Used by.** `adjoint/adjoint_defect.py:550`; `adjoint/norms.py:257`; `adjoint/second_model.py:176`, 216; `arith/front.py:405`, 417; `bounds/cell_polynomials.py:304`; `cells/block_leaves.py:377`, 435; `cells/block_zero.py:423`, 476; `cells/elimination.py:203`, 249; `cells/suprema.py:249`, 268; `count/geometry_stage.py:61`; `elimination/factor.py:1291`, 1300; `orbit/box.py:1187`; `orbit/suprema.py:246`; `orbit/torus.py:145`. Also through `check_flags` (`elimination/stored_forms.py:141`), which with several cards first takes the maximum of the words of all cards. It is called at `elimination/stored_forms.py:523`, 854, `elimination/factor.py:848`, 969, 1147, `elimination/block.py:345`, `assembly/final_system.py:196`.

**Open.** **Not in Lean.** There is no Lean theorem about this function. `FaultWord.mark_of_pass` (`Audit/Common/FaultWord.lean`) is the step behind conclusion 1, for one word and work on one stream: if the word is 0 at a test and nothing cleared it since a call, that call set no bit. That lines 252-259 are such a test, and conclusion 2, are by reading. Otherwise nothing of its own.

## `clear_faults` (lines 262-266)

It returns whether some word in the table was not 0, and sets all words to 0. Assumption: no kernel on another stream is still able to set a bit. *Caller:* the only call is `cells/block_leaves.py:284`, in `reset_after_fault`; there all kernels run on one stream. What the caller uses: afterwards all words are 0, so a report of a failed block does not reach the next block; and the returned value tells whether the stored intermediate results have to be dropped as well.

## `residue_products` (lines 286-318)

**Assumes.** One run of the kernel handles one modulus channel and one tile of 128 × 256 entries. a_ik and b_jk are the stored remainders of that channel.
- The number of terms K in one start is a multiple of 128 and at most 131056. *Caller:* 434-439; K ≤ 130944, and the inner length is a multiple of 128 (381).
- All stored remainders lie in −128..127. *They are signed bytes.*
- The table row belongs to the channel and is as `channel_table` concludes. *Caller:* 433.
- With `ADD` the result matrix holds numbers in 0..p−1 from the start before. *Caller:* `modular_tile` sets `ADD` only from the second start on (439).
- Matrix products of signed bytes with 32-bit sums are exact as long as no sum leaves 32 bits; the upper half of a 32-bit product is exact; positions in memory are computed with 64 bits. *Specification: `Audit/Common/Assumptions.md`, section 8, L13; source of Triton 3.5.1 and documents of NVIDIA.* The sums have at most 130,944 terms of modulus ≤ 2¹⁴, so they stay below 2³¹. Positions above 2³² do occur: `elimination/factor.py:1308-1317` with a real front of n = 40000, k = 7500 gives 25 channels, 32512 rows and 7296 columns, together 5.9·10⁹ bytes.
- The number of a row, channel · rows + row, is < 2³¹. *Test* 374 for both factors. For the result: rows ≤ 4096 in each channel and at most 74 channels.

**Concludes.** The only output is the result matrix, bytes in 0..p−1. After the start, entry (i, j) of the channel is ≡ Σ_k a_ik b_jk mod p, summed over this start, plus the old entry with `ADD`. Each tile is handled by exactly one run. With `LOWER` a tile is left out if all its entries have j > i + diag; those entries keep what was there before, which can be anything. No use is made of the fault word.

**Computes.** s = Σ a_ik b_jk in 32-bit integers. x = s + t_p. r = x − ⌊x·⌊2³²/p⌋/2³²⌋·p. Then r is replaced by r − p if r ≥ p. With `ADD` the old entry is added and p is taken off once more if needed. For p = 256 all steps hold as well.

**Why.** |s| ≤ 130944·2¹⁴ = 2145386496 < 2³¹, so s is exact, and 0 < x < 2³², x ≡ s mod p. With M = ⌊2³²/p⌋: x·M/2³² > x/p − 1, since x < 2³² and 2³²/p − M < 1. So the quotient is more than x/p − 2 and at most x/p, and 0 ≤ r < 2p. For r < p the number r − p wraps to a large one, so the minimum of the two is x mod p.

**Used by.** `modular_tile` (436).

**Open.** Nothing.

## `exact_pow2` (lines 321-329)

**Assumes.**
- The entries of e are integers. *Caller:* all call sites give integer tensors, from `pow2_exponent` (`arith/front.py:100-102`, 32-bit integers) or from stored exponents.
- At `elimination/numeric.py:208` an exponent is doubled in 32 bits before the call; this should not wrap. *Caller:* the page of `elimination/numeric.py` gives the reason: a wrap needs a stored exponent of size ≥ 2³⁰, and it would only spoil a proposal.

**Concludes.** One output v, of the shape of e, in binary64:
- v = 2^e exactly for −1074 ≤ e ≤ 1023;
- v = 0 for e < −1074, so here v is *smaller* than 2^e;
- v = +∞ for e > 1023.

It is never negative and never "not a number". So a caller that multiplies an upper bound by v must pay for the case v = 0, and must test for +∞.

**Computes.** The bit pattern of 2^e is put together from integers: for e ≥ −1022 the exponent field e + 1023, for −1074 ≤ e < −1022 a single bit in the fraction. There is no rounding. The value is chosen by the size of e.

**Why.** Read off the format binary64. The clamps keep the unused branches from shifting too far.

**Used by.** `arith/front.py:436`, 437, 472; `cells/elimination.py:241`, 317, 448 (under the name `pow2`); `elimination/factor.py:73` (candidates), 552, 565, 926, 1279; `elimination/numeric.py:208`, 219; `elimination/stored_forms.py:432`, 484, 778, 801. In upper bounds it stands at `elimination/factor.py:565`, 1279 (used in 1280) and `elimination/stored_forms.py:484`, 801 (used in 804); there 2⁻⁹⁰⁰ is added. The pages of these files settle the case of very small numbers:
- `elimination/factor.py:1279-1280`: the power is exact. Its exponent lies between −900 and 450, by the tests in `scale_pow2`. The products after it lose less than 2⁻⁶⁵³. The spare part of the general term pays this; the added 2⁻⁹⁰⁰ alone would not (`elimination/factor.md`, `eliminate_front_dense`, steps 1 and 4).
- `elimination/factor.py:565`: the power is 0 only where a test reports it, and 2⁻⁹⁰⁰ pays the lost products (`pending_surplus`, same page).
- `elimination/stored_forms.py:484, 801`: the power is exact wherever there is a loss, and 2⁻⁹⁰⁰ pays the lost products (`elimination/stored_forms.md`, `_pack_form` and `form_from_pieces`).

**Open.** Nothing.

## `check_pair_layout` (lines 338-345)

It returns nothing, or raises if one of these fails: hi is a matrix of real or complex doubles; its rows are stored without gaps between neighbours, and no conjugation or sign is pending; lo is absent, or has the same shape, type and distance between rows, and nothing pending. What the callers use: entry (i, k) of hi and of lo stands at i·(row distance) + k, and what stands there is the number itself. The kernels compute addresses in this way. It does not test that the matrix is on the card. Used at 350, 370, 454-456.

## `row_norms` (lines 348-361)

**Assumes.**
- Layout as in `check_pair_layout`. *Test* 350.
- At least one row. *Test* 358: a start with no row is an error of the launch.
- A row has fewer than 2³¹ numbers. *Memory:* before `arith/balls.py:814` a matrix of the same shape is turned into remainders (812), with at least 256 rows in each of at least 12 channels; for 2³⁰ columns this one array has 3·10¹² bytes. *Caller:* at `cells/elimination.py:481` there are fewer than 2¹³ columns, by the test at 476.
- Rounding upwards in +, ×, the fused operation and the square root is as documented. *Specification: CUDA.*

Nothing is assumed about the size of the entries. Without inner exponents there is also no condition on them; no call gives any.

**Concludes.** One output, a vector n with one number for each row, ≥ 0, +∞ or not a number, never −∞. If n_i is finite, all entries of row i are finite and Σ_k (|h_ik| + |l_ik|)² ≤ n_i². Overflow or underflow on the way cannot break this. With `range_check` off, as in both calls, the fault word is not touched, and the caller sees a bad row only by n_i not being finite. With `range_check` on, bit 1 is set unless n_i < 10¹⁰⁵; no call uses this.

**Computes.** The square root of Σ_k (|h_ik| + |l_ik|)². Steps: a = RU(|h| + |l|), or |h| without l; the sum of a² in some order with RU(a·a + sum) and RU(sum + sum); the root rounded upwards.

**Why.** Every step rounds upwards on numbers ≥ 0, so each intermediate value is at least the exact one. An infinite or undefined term stays so to the end. The order of the sums does not matter for this.

**Used by.** `arith/balls.py:814` (norms of the radii; there a value that is not finite gives a radius that is not finite) and `cells/elimination.py:481`.

**In Lean.** For the call of `FrequencyForm.block` only: `cells.elimination.FrequencyForm.calls.row_norms.contract` (`Audit/cells/FrequencyFormKernelCalls.lean`); the choice of one of the two kernels is in the model.

**Open.** **Not in Lean.** The other calls of this function have no Lean theorem. The two kernels `row_norms_by_warp` and `row_norms_by_block` have their contracts in Lean (`Audit/arith/kernels/residue_product.lean`).

## `to_integers` (lines 368-413)

Notation for row i of the input: numbers x_k = h_k + l_k. s_i is the row exponent, p_k the inner exponent (0 if none is given), σ = `inner_sign`, ex_k = s_i + σp_k. y(t) is the integer nearest to t, ties to even.

**Assumes.**
- Layout as in `check_pair_layout`. *Test* 370.
- The plan has the kind of the matrix, 24 ≤ bits ≤ 124, channels·(rows + 256) < 2³¹. *Test* 373-374.
- At least one row and one column. *Tests* 392, 402: otherwise the launch fails. `arith/backends.py:265` treats inner length 0 before.
- A row has fewer than 2³¹ numbers. *Memory:* the array of remainders has at least 12·256 bytes for each column, 3·10¹² bytes for 2³⁰ columns. *Caller:* the one call without remainders, `cells/elimination.py:482`, has fewer than 2¹³ columns, by the test at 476.
- If `row_exp` is given, it has an entry for every row, as 32-bit integers without gaps; no line tests either. All callers cut it from a vector of this type (`arith/front.py:132`, `elimination/factor.py:148`). *Caller for the length:* `arith/front.py:161`, 167, 202, 203, 232, 247 (parts of a vector of length n, cut as the rows); `elimination/factor.py:260` (at most 512 rows), 289 (at most `ROW_CHUNK` rows), and 168-170 with calls at 217, 222, 261, 303, 1317, 1320. All these have at most 65536 rows, the length of the vector (`elimination/factor.py:148`). For the call from `elimination/factor.py:938` a later test gives the limit in the trees of the blocks (`checks/clauses.py:906-913`); for the last system it is *taken for granted ([glue]: `Audit/Common/Assumptions.md`, section 8, N27 (f))*.
- If inner exponents are given, there is one for every column, as 32-bit integers without gaps, and |p_k| ≤ 500. *Caller:* `arith/front.py:223`, 229 and `elimination/factor.py:277`, 285; they come from `arith/front.py:194` and `elimination/factor.py:241`, where they are cut to −200..200. The function also tests |p_k| ≤ 500 (390, bit 16 of the `'torch'` word). Only −2³¹ would pass, since its modulus is not a 32-bit integer; the cut excludes it.
- With `quantise`, hi and lo are different matrices and the caller wants them overwritten. *Caller:* `arith/front.py:202`, 231, `elimination/factor.py:259`, 288, `cells/elimination.py:482`.
- hi, lo and the exponents do not change before the kernels have run. *Caller:* all work with these matrices is on the current stream.
- The step at 390 does not erase a report. It reads, changes and writes the `'torch'` word, not the shared word that the kernels write to. The `'torch'` word is changed from Python only. *Caller:* the calls with inner exponents (`arith/front.py:223`, 229; `elimination/factor.py:277`, 285) and all other lines that change this word (`elimination/factor.py:172`, 619-620; `elimination/stored_forms.py:97`, 138-140; after a failure also 256 and 265 here) run on the main stream, in order.

Nothing is assumed about the entries. A row with an entry that is not finite, or with norm ≥ 10¹⁰⁵, gives a report.

**Concludes.** Outputs: an object with the fields `n_rows`, `n_inner`, `bits`, `residue_plan`, `rows_padded` (next multiple of 256), `inner_padded` (next multiple of 128), `norm`, `rest`, `int_norm`, `row_exp`, `residues`, and with `quantise` also `rest_before_quant`; hi and lo, overwritten only with `quantise`; bits 1 and 4 of the shared fault word and bit 16 of the `'torch'` word. If there is no report, then for each row i there are integers N_k (for complex matrices N_k + iN'_k) with:
1. *Norm.* Σ_k (|h_k| + |l_k|)²·4^(σp_k) ≤ norm_i², with the old h, l. Without `quantise`, norm_i < 10¹⁰⁵.
2. *Rest.* Σ_k |x_k·2^(ex_k) − N_k|² ≤ (rest_i·2^(s_i))². If rest_i = 0, then N_k = x_k·2^(ex_k) exactly. With `quantise`, read `rest_before_quant` for rest.
3. *Size.* Σ_k |N_k|² ≤ int_norm_i² and int_norm_i ≤ 2^bits.
4. *Exponent.* |s_i| ≤ 480. If the function makes s_i, then bits − 349 ≤ s_i ≤ bits + 340, and s_i = bits for a zero row. If it is given, it is not changed.
5. *Remainders.* For k < n_inner the bytes of row i are, in −⌊p/2⌋..p−1−⌊p/2⌋, congruent to N_k (kind 0), to N_k ± jN'_k (kind 1), to N_k, N'_k, N_k + N'_k (kind 2). With `conj`, N'_k is replaced by −N'_k. For n_inner ≤ k < `inner_padded` they belong to the number 0. Rows from n_rows on are not written; nobody reads products with them. With `no_channels` the field is empty.
6. *With `quantise`.* Now hi + lo = N_k·2^(−ex_k) exactly, without the conjugation. A second call with the same exponents finds the same integers and rest 0, or it gives a report: its norm is computed from the new words and can be a little larger than before. `rest` is 0, `rest_before_quant` is the number of point 2, and `norm` bounds the norm of the new row, with the weights of point 1.

If there is a report, nothing is claimed. For |s_i| > 480 the numbers rest_i and int_norm_i are then not even written.

**Computes.** N_k = y(h_k 2^(ex_k)) + y(l_k 2^(ex_k)), formed exactly in 128 bits. With rounding:
- norm = RU of the root of the sum of a², a = RU(RU(|h| + |l|)·2^(σp)), sums upwards;
- own exponent: with v = RU(norm·(1 + 2⁻¹⁰)) and 2^(e−1) ≤ v < 2^e: s = bits − max(−340, e);
- rest of one number: q = RN(h·2^(ex)), r = RN(q − y(q)); r = 2⁻⁴⁰⁰ if h ≠ 0 and |q| < 2⁻⁴⁰⁰; both rests of a pair are added upwards, squared and summed upwards; ρ = 0 if the sum is 0, else RU(root + 2⁻⁵⁰⁰);
- int_norm = RU(RU(norm·2^s) + ρ), rest = RU(ρ·2^(−s)); bit 4 unless int_norm ≤ 2^bits;
- with `quantise`: norm = RN(RN(norm + rest)·(1 + 2⁻⁵⁰)).

**Why.** The contracts of the three kernels stand on the page of `arith/kernels/residue_product.cu`. They are started on one stream in the order norms, remainders, rests (392, 402, 406); a refused start raises an error.

*The kernels fit together.* For bits ≤ 62 the number of words is W = 2. Otherwise W = ⌈(bits+2)/32⌉, which is 3 or 4 since bits ≤ 124. So bits ≤ 32W − 2, as `row_integers` asks. The array for the partial sums has ⌈`inner_padded`/512⌉ numbers for each row, as many as `row_integers` has blocks for a row. The byte of channel c, row i and column k has the place (c·`rows_padded` + i)·`inner_padded` + k in both. In a complex matrix the two parts of entry k have the same exponent ex_k, so a sum over the positions of the kernel page is the sum over k with the squares of both parts.

*No report.* Bit 16 is not set, so |p_k| ≤ 500. Bit 1 is not set, so norm_i < 10¹⁰⁵ for all rows; NaN and +∞ would set it (`store_row_norm`, 2). Bit 4 is not set, so conclusions 1 to 5 of `row_rests` hold for all rows. Its conclusion 2 is what `row_integers` needed, so the conclusions of `row_integers` hold too.

*Points 1 to 5.*
- 1 is the conclusion of `row_norms_by_warp` and `row_norms_by_block`.
- 2 is conclusion 3 of `row_rests` times 4^(s_i), and its conclusion 5.
- 3 is its conclusion 4. A change of sign of N'_k changes no square.
- 4: |s_i| ≤ 480 is its conclusion 1. If the kernel makes s_i, `store_row_norm`, 3, gives the two limits. A zero row has norm 0, since all sums and the root are 0, and then s_i = bits.
- 5 is conclusion 2 of `row_integers` with the conclusion of `emit_residues`.

*Point 6.* The first sentence is conclusion 3 of `row_integers`, and so is the second one: there every number is already an integer times 2^(−ex_k), and the partial sums are 0. For the norm let h', l' be the new words, and d, d' the distances of h_k·2^(ex_k) and l_k·2^(ex_k) from the nearest integers. Then |h'| + |l'| ≤ |h_k| + |l_k| + (d + d')·2^(−ex_k). By the triangle inequality with the weights of point 1, by point 1, and by the second sentence of conclusion 3 of `row_rests`, the norm of the new row is at most norm_i + rest_i. Line 410 adds and multiplies with two roundings to nearest, by 1 + 2⁻⁵⁰ = 1 + 8u. The result is at least (1−u)²(1+8u)(norm_i + rest_i) ≥ norm_i + rest_i. Nothing is lost near 0: norm_i is 0 or ≥ 2⁻⁵³⁷, and norm_i = 0 means a zero row, with rest_i = 0. Nothing overflows: rest_i = RU(ρ·2^(−s_i)) with ρ ≤ int_norm_i ≤ 2¹²⁴ and s_i ≥ −480, so rest_i ≤ 2⁶⁰⁴. ∎

**Used by.** `arith/balls.py:812`, 873, 876; `arith/front.py:151` (from 160, 166, 246), 202, 203, 223, 229, 231, 430, 431; `elimination/factor.py:168`, 259, 277, 285, 288; `cells/elimination.py:482`; `product` (527, 528). Callers that need exact factors test rest = 0 on the card: `arith/front.py:147`, `elimination/factor.py:172`.

**Open.** Nothing.

## `modular_tile` (lines 416-440)

**Assumes.** The factors are row integers; the rows i0 ≤ i < i1 of the first and j0 ≤ j < j1 of the second are wanted, i0 < i1, j0 < j1.
- Both factors have the same plan and equal `inner_padded`, and bits_a + bits_b ≤ B. *Test* 419-420.
- The true inner lengths are equal. Only the padded lengths are tested: unequal lengths, for example 5 and 6, are both padded to 128, and the product is formed as if the shorter factor had zero columns, without a report. *Caller, by reading the calls:* `arith/front.py:160` with 166, 202 with 203, 223 with 229, 231 with 203 or 246; `elimination/factor.py:217` with 222, 259 with 261, 277 with 285, 288 with 261 or 303, 1317 with 1320: both are cut with the same columns. `arith/balls.py:873` with 876: both lengths are doubled. For `arith/balls.py:834`, 867 it is an assumption of `ball_product` and `ball_product_sharp`. It goes up to `mm`, `hm` and `product_nt` (`arith/backends.py:239-309`), which do not compare the lengths either, and to `orbit/torus.py:113`, `orbit/suprema.py:230`, `orbit/box.py:479`, 1074, `defect/projected.py:336`: at these five both factors are cut with the same list. The calls in `cells/` agree (`arith/backends.md`, `BallBackend.product_nt`, "Equal lengths"); the one exception, `cells/band_closing.py:251`, where a wrong length would not be noticed, is reached by no certified call. A comparison of the two lengths in the program would still be good.
- The remainders exist, that is, `no_channels` was off. *Caller:* the only call with it on, `cells/elimination.py:482`, is not used in a product.
- A given buffer has the right size. *Test* 429; no call gives one.
- i0 is a multiple of 128 and j0 of 256, so that the padded tiles stay inside the rows of one channel (`rows_padded` is a multiple of 256). No line tests it. *Caller:* all four calls count i0 and j0 from 0 in steps of 4096 and of 8192 or 4096 (483-493; `arith/front.py:175-181`; `elimination/factor.py:224-229`, 1315-1324).
- The contract of `residue_products`.
- Triton starts its kernel (436) on the current stream of PyTorch, on which the kernels before and after it run too. The program hands no stream to Triton. *Specification: `Audit/Common/Assumptions.md`, section 8, L18; source of Triton 3.5.1 and PyTorch 2.9.1.* So the stored remainders are finished when the products are formed, and `crt_tile` reads a finished buffer.

**Concludes.** Outputs: the buffer, the padded number of rows (next multiple of 128 of i1 − i0) and of columns (next multiple of 256 of j1 − j0). In each channel, for i0 ≤ i < i1 and j0 ≤ j < j1, the byte lies in 0..p−1 and is ≡ Σ_k r_ik r'_jk mod p, summed over the whole inner length; r and r' are the stored remainders. With `diag` = d this holds for entries with (j − j0) ≤ (i − i0) + d; other entries can be anything. The padding of the buffer can be anything. The factors and the fault word are not changed. The options `buf`, `add`, `k0`, `k1` are not used by any call.

**Computes.** The inner length is cut into pieces of 130944. The first start of `residue_products` writes, the later ones add modulo p. Padded columns add r·r' ≡ 0, because they belong to the number 0.

**Why.** Induction over the pieces with the contract of `residue_products`. A tile left out has all its entries above the line j = i + d, also in the later starts.

**Used by.** `product_of_integers` (493); `arith/front.py:180`; `elimination/factor.py:229`, 1324.

**Open.** Nothing.

## `crt_tile` (lines 443-464)

Notation: s_i and t_j are the row exponents of the two factors, N_ik and N'_jk the integers whose remainders are stored, after a possible conjugation. `elimination/factor.py:159`, 162 changes the sign of the stored remainders in some columns of the second factor; then N'_jk has the changed sign. The bound int_norm is the same. N = Σ_k N_ik N'_jk, a complex integer for complex matrices. Z = αN·2^(−s_i−t_j).

**Assumes.**
- The buffer is what `modular_tile` returned for the same factors, the same rows and columns and the same `diag`. *Caller:* 493-494; `arith/front.py:180-184`; `elimination/factor.py:229-233`, 1324-1326.
- Both factors have no report. *Caller:* reads the fault word later.
- α = ±2^g with −21 ≤ g ≤ 19. *Test* 448. All calls have α = 1 or −1.
- C and the output have the shape of the tile and the kind of the plan; layouts as in `check_pair_layout`; no low part of C without a high part. *Tests* 451-457. A missing C counts as 0.
- C and the output are the same storage or do not overlap. *Caller:* the same at `arith/front.py:183`, `elimination/factor.py:232`, 1326; different in all calls of `product_of_integers` (`arith/front.py:212`: the copy at 192 is overwritten, not C).
- The contract of `rp_crt`, and exact sums with error term (`sum_exact`). *Page of the kernels.*
- The tables of the plan are right (in Lean `PlanOk`). *Supplier: `ModuliPlan.__init__`, `device_struct` and `channel_table` on this page; see the remarks there.*

Nothing is assumed about the size of C.

**Concludes.** Outputs: the matrices Oh and Ol if given (O3 is absent in every call), and bit 2 of the fault word. If there is no report, then for each wanted entry (with `diag` = d: j ≤ i + d inside the tile; the others are not written) and for its real and its imaginary part, with out = Oh_ij, lo = Ol_ij, C = C_hi + C_lo:
1. If out is finite, then C_hi, C_lo and lo are finite, |out + lo − (Z + C)| ≤ (6/5)u²|out| + 2⁻¹⁵¹·((201/100)|Z| + |C_hi| + |C_lo|), and |lo| ≤ u|out|.
2. If Ol is absent, point 1 holds with the number lo that would have been stored. So out alone differs from Z + C by at most u|out| more.
3. If in a part out is finite, N = 0 and both words C_hi, C_lo are 0, then out and lo are 0 in this part. So a diagonal with imaginary words 0 keeps them, if N is real there and out is finite. (C_hi = −C_lo ≠ 0 is not covered.)

If out is not finite, nothing is claimed; the callers test their results or bounds for this. For complex entries point 1 holds with moduli as well.

*When out is certainly finite.* Let b_a, b_b be the numbers of bits of the two factors. If s_i ≥ b_a − 349, t_j ≥ b_b − 349 and the two words of C are finite and at most 2¹⁰⁰⁰ in modulus, then out is finite (`crt_entries`, last conclusion). In point 3 the words of C are 0, so only the two lower limits are needed there. *Callers:* `to_integers` keeps them when it makes the exponents itself (its point 4). Exponents that are handed in are equal to the number of bits: the vector is filled with it at `arith/front.py:132` (handed on at 161, 167, 202, 203, 232, 247; cut to its first entries at 338) and at `elimination/factor.py:148` (handed on at 170, 260, 289). The second vector has 65536 entries, so there this holds for at most so many rows (the warning on the length of `row_exp` under `to_integers`).

**Computes.** Z + C. Steps: the remainders times the CRT weights are added, digit by digit to the base 2³⁸, exactly; a multiple q·P is taken off, q from the three rounded quotients; after carrying, the digits are those of an integer N\* ≡ N mod P. This is added up as three doubles. The leading one, h, is tested by |h| ≤ RU(RU(int_norm_i·int_norm_j)·(1 + 2⁻⁴⁰)) (bit 2 if not, and if |q| ≥ 2¹⁵). The three are scaled by the powers of two, then C_hi and C_lo are added, and the sum is written as a pair.

**Why.** The contract used is that of `crt_entries` on the page of `arith/kernels/residue_product.cu`, which rests on `accumulate_digits` and `crt_finish` there.

*Step 1, the bytes are the remainders of N.* Fix a modulus p. Congruences are mod p, and sums go over k. For kind 1, a + ib → a ± jb respects sums and products, since j² ≡ −1. Write N_ik = a_k + ib_k and N'_jk = a'_k + ib'_k. By `to_integers`, 5, and `modular_tile` the bytes r₀, r₁, r₂ of the entry lie in 0..p−1, and
- kind 0: r₀ ≡ Σ N_ik N'_jk = N;
- kind 1: r₀ ≡ Re N + j·Im N and r₁ ≡ Re N − j·Im N;
- kind 2: r₀ ≡ Σ a_k a'_k, r₁ ≡ Σ b_k b'_k, r₂ ≡ Σ (a_k + b_k)(a'_k + b'_k). So r₀ − r₁ ≡ Re N and r₂ − r₀ − r₁ ≡ Im N.

This is what `accumulate_digits` assumes. If the stored remainders of a column change their sign, all channels change it, and this is the change of sign of N'_jk.

*Step 2, the other assumptions of `crt_entries`.* The two numbers int_norm bound the norms of the rows of integers (`to_integers`, 3), and they are at most 2^(bits_a) and 2^(bits_b). bits_a + bits_b ≤ B was tested in `modular_tile` for the same factors. |s_i|, |t_j| ≤ 480 (`to_integers`, 4). Line 448 stops for α = 0, ±∞ and NaN, because their mantissa is not ±½; a pass means α = ±2^(e−1) with |e| ≤ 20, so −21 ≤ g ≤ 19. The plan passed its tests, and its tables are right (`ModuliPlan.device_struct`). The kernel gets `diag` as the shift of the rows and 0 as that of the columns; so exactly the entries with j ≤ i + d are written.

*Step 3, the conclusions.* For each part, point 1 is conclusion 1 of `crt_entries`, with Z = α·2^(−s_i−t_j)·N. Point 2: |lo| ≤ u|out|, and leaving out Ol does not change out. Point 3: let out be finite and N, C_hi and C_lo be 0 in this part. Then the second summand in point 1 is 0, and point 1 gives |out + lo| ≤ (6/5)u²|out|. With |lo| ≤ u|out| this is (1 − u − (6/5)u²)|out| ≤ 0, so out = 0 and lo = 0. *Moduli:* let both parts of out be finite. In each part the error is at most a sum of four terms. By the triangle inequality in the plane, the modulus of the error is at most the same sum with the moduli of out, Z, C_hi, C_lo; likewise for |lo| ≤ u|out|. ∎

**In Lean.** `crt_tile.contract` (`Audit/arith/residue_product.lean`): if there is no report, points 1 to 3 hold for every wanted entry and out is finite under the limits above (`EntryDone`; point 1 with moduli, where the high words are finite: `EntryDone.moduli`); the other places are unchanged. Its hypotheses are: what a factor without a report satisfies (`FactorOk`, which `to_integers.factor` in `Audit/Common/ProductOfIntegers.lean` gives); the tables of the plan (`PlanOk`, see `ModuliPlan.device_struct`, "Checked over all plans"); a padded length above 0; bits_a + bits_b ≤ B (tested at 419-420); the tile lies in the two factors and in the padded buffer; the buffer holds what `modular_tile` puts there; a row of the output has room for the parts of the tile. For the length 0, `to_integers` would start a kernel with an empty grid, which the card refuses, so no call gets here (by reading; see `BallBackend.product_nt`, K = 0). The test of line 448 is part of the model; the tests of shapes and layouts (451-457) are not. That C may be the same storage as the output rests on the model, which takes C as a separate input (by reading).

**Used by.** `product_of_integers` (494); `arith/front.py:183`; `elimination/factor.py:232`, 1326.

**Open.** Nothing.

## `product_of_integers` (lines 467-496)

**Assumes.**
- The assumptions of `modular_tile` and `crt_tile` for both factors, C and the output. *Tests* and *callers* as there. The equal true inner lengths are supplied there, by reading the calls.
- If one factor has inner exponents p_k, the other has the same ones with the opposite sign. *Caller:* `arith/front.py:223` with 229 and `elimination/factor.py:277` with 285 use the same vector with `inner_sign` 1 and −1. All other calls have none. Nothing tests it.
- C has the shape rows of A × rows of B. *Test* 451 for each tile. It gives only "at least as many rows and columns": of a larger C the first rows and columns would be used without a report. *Caller* for equality: `arith/front.py:212`, 234 and `elimination/factor.py:265`, 292 give parts cut like the factors; `arith/front.py:433` hands on the matrix E of `gram_lower_bound`, whose section gives its shape: exactly n rows and n columns. The same holds for a given output.
- With `lower`, only entries j ≤ i of the result are used, or the caller wants the others as they were. *Caller:* `arith/front.py:212` and `elimination/factor.py:265` read the lower triangle only (`diag` = 0 in the next line); `arith/front.py:433` returns the matrix, zero above the diagonal.

**Concludes.** Outputs: the pair (hi, lo), new or the one given; `lo` may be absent (`None`) in a given pair; bit 2 of the fault word. Let ã_ik = N_ik·2^(−s_i−p_k) and b̃_jk = N'_jk·2^(−t_j+p_k) be the numbers on the grid that stand for the factors. Then Z_ij = α Σ_k ã_ik b̃_jk. If there is no report, each entry satisfies points 1 to 3 of `crt_tile` with this Z. For `lower` this holds for j ≤ i; the entries j > i are 0 in a new result and unchanged in a given one. How far ã, b̃ are from the true factors is said by `error_bound`.

**Computes.** The matrix is cut into tiles of 4096 × 8192 entries (4096 × 4096 for complex ones). For each tile `modular_tile` and `crt_tile`. With `lower` the columns end at the last row of the tile, and `diag` = top − left if the tile meets the part above the diagonal.

**Why.** The powers 2^(±p_k) cancel in each term, so Z_ij = α·2^(−s_i−t_j) Σ_k N_ik N'_jk. The tiles are disjoint and cover all wanted entries. A tile gets no `diag` only if right − 1 ≤ top; then all its entries have j ≤ i.

**In Lean.** `product_of_integers.once` and `product_of_integers.contract` (`Audit/arith/residue_product.lean`). The first: the tiles cover every wanted entry exactly once, for all sizes. The second: without a report every wanted entry is as `crt_tile.contract` says with this Z, so point 3 asks that out is finite; with `lower` the entries j > i keep what was there before. That a new result holds zeros there (473-476) is by reading. It assumes the tables of the plan, two factors without report with the same padded length above 0 (from `to_integers.factor`), bits_a + bits_b ≤ B, and that a row of the output has room for n_b entries. What the buffers hold is not assumed; it is proved from the model of `modular_tile`. That the two factors have the same true length and opposite inner exponents is supplied by the callers, as above. `product_of_integers.example_run` gives a run without a report (two factors of one row of zeros).

**Used by.** `arith/balls.py:834`, 867, 880; `arith/front.py:212`, 230, 234, 433; `elimination/factor.py:265`, 284, 292; `product` (529).

**Open.** Nothing.

## `rows_of_op` (lines 503-512)

From a matrix or a pair X it returns two matrices and a flag. For `'N'`: the rows of X, flag false. For `'T'` and `'H'`: the rows of the transposed matrix; the flag is true for `'H'` and says that the conjugation is still to be made. No number is changed. If the rows are not stored without gaps, a copy is made. Assumption: op is one of these three; any other word would be read as `'T'`. *Callers:* `arith/front.py:426` (`'H'`; it drops the flag and conjugates by its own option at 430), and `product` (519, 520). The layout of the result is tested by `check_pair_layout` in `to_integers`.

## `error_bound` (lines 536-545)

**Assumes.**
- `norm` and `rest` of both factors are as in points 1 and 2 of `to_integers`, without a report. *Caller:* `arith/balls.py:835`, 868, 881, `arith/front.py:434` and `product` (529) give the results of `to_integers`; the word is read later.
- α = ±2^g with −21 ≤ g ≤ 19. *Caller:* 1 in all calls but `product`; and the same α passes the test at 448 in `product_of_integers`.
- Nothing overflows and nothing is lost near 0: without a report norm ≤ 2⁶⁰⁵ (below 10¹⁰⁵ without `quantise`) and rest ≤ 2⁶⁰⁴; norm is 0 or ≥ 2⁻⁵³⁷, rest is 0 or ≥ 2⁻⁹⁸⁰, and norm = 0 forces rest = 0. *From `store_row_norm`, 1, and `row_rests`, 1, 4 and 5, on the page of `arith/kernels/residue_product.cu`: rest ≤ 2¹²⁴·2⁴⁸⁰; with `quantise` norm is the rounded norm + rest. The last point, norm = 0 forces rest = 0, is not in these conclusions: norm = 0 means a zero row (`row_norms`); then `row_integers` reads every number without a rest, the partial sums are 0 (its **Computes**), and so ρ = 0 (**Computes** of `row_rests`). Lean: `to_integers.contract`.*

**Concludes.** Four vectors `row1`, `row2` (one number for each row of A) and `col1`, `col2` (one for each row of B). If there is no report, all are finite and ≥ 0. With a report each is still ≥ 0, +∞ or NaN, never −∞, if `to_integers` made the row exponents itself, as in all calls; then |s_i| ≤ 480 and all norms and rests were written. If there is no report, then for all i, j, in exact arithmetic:

row1_i·col1_j + row2_i·col2_j ≥ |α|·( rest_i·norm'_j + (norm_i + rest_i)·rest'_j + 2⁻¹⁴⁵·(norm_i + rest_i)·(norm'_j + rest'_j) ),

where the dashes mark the second factor. Also one by one, if there is no report:
- row1_i ≥ |α|·(rest_i + 2⁻¹⁴⁵·(norm_i + rest_i)) and row2_i ≥ |α|·(norm_i + rest_i);
- col1_j ≥ norm'_j + rest'_j and col2_j = rest'_j;
- from above: row1_i and row2_i are at most 1.01·|α|·(norm_i + rest_i), and col1_j and col2_j are at most 1.01·(norm'_j + rest'_j). `gram_lower_bound` in `arith/front.py` uses this with α = 1.

So col1_j is at least the norm of row j of the stored second factor, and row2_i at least |α| times the norm of row i of the stored first factor. Here the norm is the root of Σ_k (|h_k| + |l_k|)²·4^(σp_k), point 1 of `to_integers`; with `quantise` it is that of the new row. `ball_product` in `arith/balls.py` uses these two.

Together with `product_of_integers` the joint inequality gives what the callers use. Let x_ik, x'_jk be the true entries of the factors (conjugated if asked for; for a factor made with `quantise` the entries of the new matrix), let the inner exponents of the two factors be opposite, as in `product_of_integers`, and |C_lo| ≤ |C_hi| in each part. If there is no report and out is finite, then

|out + lo − (C + α Σ_k x_ik x'_jk)| ≤ row1_i·col1_j + row2_i·col2_j + 2⁻¹⁰⁵·|out| + 2⁻¹⁴⁹·|C_hi|.

The two products and the sum on the right are not computed here. Whoever computes them pays for the rounding and for underflow.

**Computes.** With c = 1 + 2⁻⁴⁸: n = RN(RN(norm + rest)·c); row1 = RN(RN(rest + n·2⁻¹⁴⁵)·|α|c); row2 = n·|α|; col1 = RN(RN(norm' + rest')·c); col2 = rest'. In row1 the product n·2⁻¹⁴⁵ is exact.

**Why.** Write n, r for norm and rest of the first factor, n', r' for the second, τ = 2⁻¹⁴⁵, and c = 1 + 2⁻⁴⁸ = 1 + 32u.

*The four single bounds.* A rounded sum or product, if it is not below 2⁻¹⁰²² in the case of a product, is at least 1−u times the exact one. And (1−u)²(1+32u) ≥ 1. So col1 ≥ n' + r', and the number called n in Computes, here ν, is ≥ n + r. If n = 0, all numbers of the first factor are 0. Otherwise ν ≥ 2⁻⁵³⁷, so ν·τ is exact and ≥ 2⁻⁶⁸². |α| is a power of two between 2⁻²¹ and 2¹⁹, so |α|c is a double, and ν·|α| is exact. So row2 ≥ |α|(n + r). row1 comes from the sum r + ντ and the product with |α|c, two roundings, so row1 ≥ (1−u)²c·|α|(r + ντ) ≥ |α|(r + τ(n+r)). No product here is below 2⁻⁷⁰⁴ unless it is 0. col2 = r' as it stands. All results are below 2⁶²⁶, so they are finite.
*From above:* in the same way a rounded sum or product is at most 1+u times the exact one, and (1+u)²c ≤ 1 + 2⁻⁴⁷. So ν ≤ (1 + 2⁻⁴⁷)(n + r), col1 ≤ (1 + 2⁻⁴⁷)(n' + r') and row2 = |α|ν. And row1 ≤ (1 + 2⁻⁴⁷)·|α|(r + τν) ≤ (1 + 2⁻⁴⁷)(1 + 2⁻¹⁴⁴)·|α|(n + r). All are below the claimed bound; col2 = r' is clear.
With a report: norm and rest are ≥ 0, +∞ or NaN, and so are sums of them and products with positive numbers.

*The joint bound.* Multiply out: row1·col1 + row2·col2 ≥ |α|·[(r + τ(n+r))(n'+r') + (n+r)r'], and (r + τ(n+r))(n'+r') ≥ rn' + τ(n+r)(n'+r').

*The product.* Let ã_k = N_ik·2^(−s_i−p_k) and b̃_k = N'_jk·2^(−t_j+p_k) as in `product_of_integers`, and x_k, x'_k the true entries of row i and row j. For a row a let ‖a‖₊ be the root of Σ |a_k|²·4^(p_k), and ‖a‖₋ the same with 4^(−p_k). By Cauchy and Schwarz |Σ a_k b_k| ≤ ‖a‖₊·‖b‖₋, since the weights cancel. Points 1 and 2 of `to_integers` give ‖x‖₊ ≤ n, ‖x − ã‖₊ ≤ r, ‖x'‖₋ ≤ n', ‖x' − b̃‖₋ ≤ r'; hence ‖ã‖₊ ≤ n + r and ‖b̃‖₋ ≤ n' + r'. (With `quantise` x = ã, r = 0, and point 6 gives ‖x‖₊ ≤ n.) So
 |Σ x_k x'_k − Σ ã_k b̃_k| = |Σ (x_k − ã_k)x'_k + Σ ã_k(x'_k − b̃_k)| ≤ rn' + (n+r)r'.

*Together.* Z = αΣ ã_k b̃_k, so |Z| ≤ |α|(n+r)(n'+r'). By point 1 of `crt_tile`, with moduli, out + lo differs from C + Z by at most (6/5)u²|out| + 2⁻¹⁵¹(2.01|Z| + |C_hi| + |C_lo|). Here (6/5)u² ≤ 2u² = 2⁻¹⁰⁵, 2.01·2⁻¹⁵¹ < 2⁻¹⁴⁹ < τ, and 2⁻¹⁵¹(|C_hi| + |C_lo|) ≤ 2⁻¹⁵⁰|C_hi|. Adding |α|·(rn' + (n+r)r') and using the joint bound gives the claim. ∎

**In Lean.** `error_bound.contract` (`Audit/arith/residue_product.lean`): the four vectors, the single bounds and the joint inequality. `error_bound.product`: the inequality for one entry from point 1 of `crt_tile` and points 1 and 2 of `to_integers`. In `Audit/Common/ProductOfIntegers.lean`, `product_of_integers.middleFits` joins it with `product_of_integers.contract` and gives what the Lean contracts of `ball_product` and `ball_product_sharp` assume of the product of the middles. `product_of_integers.secondFits` does the same for the second product of `ball_product_sharp`, with 40 bits, on real rows. That one needs s_i, t_j ≥ 40 − 349 and s_i + t_j ≤ 899; point 4 of `to_integers` gives both.

**Used by.** `arith/balls.py:835`, 868, 881; `arith/front.py:434`; `product` (529).

**Open.** **Not in Lean.** After a report: the Lean theorem takes as a hypothesis that norm and rest are ≥ 0, +∞ or NaN. For the norm that the norm kernels write, their Lean contracts give this also after a report. For rest, and for the norm that line 410 forms from it with `quantise`, it is only read.

## Other functions

| function | what it is |
|---|---|
| `product` (515-529) | proposal. Product of two pairs with rounding to 110 bits. Only caller `_rounded` (`elimination/factor.py:54-56`), for candidate factors. The tests that decide: the residual after rounding to the grid (`elimination/factor.py:259-266`) and the bound at 1148 or 1292. |
| `product_of_integers.cut` (490-491) | part of `product_of_integers`: the tile of a matrix, or nothing |
| `rows_of_op.rows` (507-508) | part of `rows_of_op`: rows without gaps |
| `rows_of_op.rows` (510-511) | part of `rows_of_op`: the same for the transposed matrix |
| `native` (112-118) | glue: builds the kernels once (*contract of `compile_source`, `Audit/arith/build.md`*), tests the size of the structure of constants |
| `ArithmeticFault.__init__` (213-215) | glue: exception with a `kind` |
| `device_key` (221-225) | glue: name of the card with its number |
| `ptr` (269-270) | glue: address of an array, 0 for none |
| `stream` (273-274) | glue: the current stream |
| `ensure_ok` (281-282) | glue: raises if the start of a kernel returned an error |
| `as_real_view` (332-335) | glue: complex matrix seen as pairs of reals |
| `as_pair` (499-500) | glue: a matrix becomes a pair without low part |
| `error_matrix` (548-554) | never called |
