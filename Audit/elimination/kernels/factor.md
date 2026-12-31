# elimination/kernels/factor.cu

Programs for the graphics card (kernels) that move Hermitian matrices between two forms: pairs of doubles, and whole numbers of 96 bits.
A large elimination keeps its matrices and its factor as such whole numbers. The kernels round pairs to whole numbers, read them back without error, add them to a matrix, change their order and signs, and form their remainders modulo small primes and prime powers. One kernel gets the exact sum of products back from remainders and subtracts it from a pair.
In the matrices only three steps round: pairs to whole numbers (`pack_rows`, `pack_piece`), the sum of two pairs (`extend_add`), and the last step of `reconstruct`. The lists of row maxima are rounded upwards.
The results go to `elimination/stored_forms.py`, and from there to `elimination/factor.py`, `elimination/numeric.py` and `assembly/final_system.py`.

## Words used on this page

- **Numbers.** u = 2^(−53). RN rounds to nearest, RU upwards. y(t) is the whole number nearest to t, ties to the even one. NaN is "not a number". A *pair* (h, l) of doubles stands for the exact number h + l. A complex entry has two parts, c = 0 (real) and c = 1 (imaginary), with one pair each. κ = 1 for a real matrix, 2 for a complex one. A line number without a file belongs to this file.
- **The words of N.** For −2^95 ≤ N < 2^95 they are the three digits of N + 2^95 to the base 2^32, lowest digit first. Every three 32-bit words are the words of exactly one such N.
- **Packed row.** It has 3κ planes of `plane` words each. Word t of part c of entry j stands at place (3c+t)·plane + j. A row of the factor has four more words behind the planes; two of them hold a check sum.
- **Stored form.** The entries i ≥ j of a Hermitian matrix as whole numbers N_ij, with an exponent e_i for each row. The entry is N_ij·2^(e_i+e_j−92). The rows are cut into *panels*, that is, groups of neighbouring columns. Entries of the **factor** are N·2^(−90).
- **Check sums.** Sums modulo 2^64 of the words times fixed odd numbers. They detect damaged or misplaced words. A test of a check sum can only stop the program; no conclusion on this page rests on it.
- **Fault word.** One 32-bit integer on the card. A kernel whose test fails sets a bit in it by an atomic operation (2: remainders, 4: scaling or range, 16: stored rows) and goes on (`Common/Words.md`, section 5). "**No report**" means: this call has set no bit. If there is a report, nothing is claimed about the results of the call.
- **Streams.** A call starts a kernel; it runs later, in order, on the current stream of the caller. "After the call" means: when it has run. `elimination/factor.py` uses a main stream and three side streams. While side streams work, the word is changed only by atomic operations of kernels, so no bit is erased (`Audit/Common/Assumptions.md`, section 8, N27 (e); see `unpack_rows`).
- **After a failure.** No kernel here changes its input matrices or its input words; only `add_lower`, `unpack_rows` and `reconstruct` change a target in place. When `elimination/numeric.py:346` catches a failure, it clears the fault word (354) and starts again with new targets (235, 318; `elimination/factor.py:654-699`).
- **Zero size.** With no rows (or no columns) the start functions return 0 and nothing happens.

## `to_words` (lines 22-27)

It writes the words of N, where N is given as N mod 2^128. This is exact for −2^95 ≤ N < 2^95; for other N the upper bits are lost. *Tests:* lines 130 and 456. If they pass, |N| ≤ 2^94 + 2^93 < 2^95, because the bounds there are 2^94 or less (see `pack_rows` and `pack_piece`). If they fail, bit 4 is set. The callers, lines 134 and 458, use that `read_words` with `words_to_pair` gives N back.

## `zero_words` (lines 29-33)

It gives the words of the number 0, that is, the digits 0, 0, 2^31. There is no assumption. Callers: lines 268, 399, 459.

## `negate_words` (lines 38-44)

It replaces the words of N by the words of −N, exactly, for −2^95 < N < 2^95. Reason: the new number is 2^96 − (N + 2^95) = −N + 2^95. For N = −2^95 the words stay as they are, which is wrong. *Tests:* this N is never stored. All stored numbers come from `pack_rows` (test at line 130), `pack_piece` (test at 456), are 0 (`elimination/stored_forms.py:811-812`), or come from `renumber_entries`, which keeps |N|. So |N| ≤ 2^94 + 2^93. Callers: line 270 (conjugate of an entry of the factor), line 404 (sign and conjugate in a stored form).

## `read_words` (lines 52-55)

It reads the three words of part c of entry j of a packed row, from the places (3c+t)·plane + j, t = 0, 1, 2. This is exact. Assumption: the row was packed with the same number `plane`, or the row pointer is moved by some columns and `plane` is the distance of the planes in memory. *Caller:* lines 166 and 214 with `plane` from `elimination/factor.py:491, 494` and `elimination/stored_forms.py:577-591`; line 401 with the width of the old panel, lines 392-394. The callers use that they get what `write_words` has written.

## `write_words` (lines 57-60)

It writes three words to the places (3c+t)·plane + j, t = 0, 1, 2, and nothing else. This is exact. Assumption: j < plane, so that different (c, j) have different places. *Caller:* lines 135 and 407: the loops over j end at `plane` (at 135 `width` and `plane` are the same number, `elimination/stored_forms.py:273-276`); line 461: the column lies in the panel, see `pack_piece`.

## `words_to_pair` (lines 63-68)

**Assumes.** Nothing about the three words. A right shift of a negative 64-bit integer keeps the sign, and whole numbers up to 2^53 in modulus are changed to doubles exactly. *Specification: `Common/Assumptions.md`, section 1, and for the change to doubles IEEE 754. For the shift: C++20 demands it, older versions leave it to the compiler.*

**Concludes.** Outputs: the pair (x, y); nothing else. For the number N of the three words:
- x + y = N exactly, x = RN(N), |y| ≤ u|x|;
- x and y are whole numbers, |x| ≤ 2^95.

All words are covered, also N = −2^95.

**Computes.** The number N as a pair. H = ⌊N/2^43⌋ and R = N − 2^43·H are taken from the bits. Then x = RN(2^43·H + R), and y is the exact error of this sum.

**Why.** |H| ≤ 2^52 and 0 ≤ R < 2^43, so H, R and 2^43·H are doubles without rounding. `sum_exact` gives x + y = 2^43·H + R = N exactly and |y| ≤ u|x|; its second argument is far below the largest double, so y is finite. y is the difference of two whole numbers.

**Used by.** `unpack_rows`, line 216.

**Open.** Nothing.

## `extend_add` (lines 71-79)

**Assumes.** There is a power of two g ≥ 2^(−1074) such that
- h, l, x, y, as far as they are finite, are integer multiples of g;
- |l| ≤ u|h| and |y| ≤ u|x| + g.

*Caller:*
- line 223 (`unpack_rows`): g = 2^(−1074). |y| ≤ u|x| comes from `words_to_pair`; |l| ≤ u|h| from the state of the target, see there.
- line 362 (`add_lower`): g depends on the scaling. The test at line 359 gives |y| ≤ u|x| + g only, not |y| ≤ u|x|. See there.

**Concludes.** Outputs: the pair (h', l'); nothing else.
1. If l' is finite, then h, l, x, y and h' are finite. If h, l, x, y are finite and |h|, |x| ≤ 2^1000, then l' is finite.
2. If l' is finite: |h' + l' − (h+l+x+y)| ≤ 3u²(1+4u)(|h|+|x|).
3. If l' is finite: |l'| ≤ u|h'|, and h', l' are again multiples of g.
4. If h = l = 0, x and y are finite and |x| ≤ 2^1000: h' + l' = x + y exactly. (Without a limit this is false near the largest double Ω: for x = Ω, y = 2^970 the sum s₂ is infinite, and h' and l' are "not a number". Both users have |x| ≤ 2^695 or |x| < 10^200.)
5. If all four numbers are 0, so are h' and l'.

**Computes.** The sum of two pairs, h + l + x + y.
- s + e = h + x and t + r = l + y, both exact, with s = RN(h+x), t = RN(l+y)
- e₁ = RN(e + t)
- s₂ + e₂ = s + e₁, exact, with s₂ = RN(s + e₁)
- e₃ = RN(e₂ + r)
- h' + l' = s₂ + e₃, exact, with h' = RN(s₂ + e₃)

So only two steps lose something: e₁ and e₃.

**Why.** (R1), (R3), (R5) are the facts on the page of `arith/kernels/exact_arith.cuh`. Put T = |h| + |x|.
- *(a) One sum.* Let v be the exact sum of two doubles that are multiples of g, and RN(v) finite. Then RN(v) is a multiple of g and |RN(v) − v| ≤ u|v|; and if RN(v) ≠ v, then g < u|v|. *Proof:* v is a multiple of g = 2^k, k ≥ −1074. If |v| ≤ 2^53·g, then RN(v) = v by (R1). Else let 2^(t+52) ≤ |v| < 2^(t+53). Then t > k, and by (R3) RN(v) is a multiple of 2^t with an error of at most 2^(t−1) = u·2^(t+52) ≤ u|v|. And g = u·2^(k+53) < u|v|.
- *Conclusion 1, first half.* Let l' be finite. By conclusion 1 of `sum_exact` s₂, e₃ and h' are finite and the last sum is exact. By (R5) finite results have finite arguments: e₃ gives e₂ and r, s₂ gives s and e₁, e₁ gives e and t. As r, e and e₂ are finite, the other three uses of `sum_exact` are exact too, and h, x, l, y are finite.
- *Second half.* Let h, l, x, y be finite and |h|, |x| ≤ 2^1000. If g > 2^1000, then h = x = 0, so l = 0, |y| ≤ g and y is 0 or ±g; this is case 4 below. If g ≤ 2^1000, then |l| ≤ 2^947 and |y| ≤ 2^947 + 2^1000. All sums are then below 2^1005, and by conclusion 3 of `sum_exact` all errors are finite, l' as well.
- *Conclusion 2.* Put d₁ = e₁ − (e+t) and d₂ = e₃ − (e₂+r). The four sums are exact, so h' + l' = s₂ + e₂ + r + d₂ = s + e + t + d₁ + r + d₂ = (h+x) + (l+y) + d₁ + d₂. By (a) all numbers here are multiples of g.
  - |e| ≤ uT and |s| ≤ (1+u)T. As |l+y| ≤ uT + g: |t| ≤ (1+u)(uT+g) and |r| ≤ u(uT+g).
  - |e+t| ≤ (2u+u²)T + (1+u)g. If d₁ ≠ 0, then g < u|e+t| by (a), so |e+t|·(1−u−u²) ≤ (2u+u²)T, hence |e+t| ≤ (2u+4u²)T and |d₁| ≤ (2u²+4u³)T.
  - |s+e₁| ≤ (1+u)T + (1+u)((2u+u²)T + (1+u)g) = (1+u)³T + (1+u)²g, and |e₂| is at most u times this. So |e₂+r| ≤ u((1+u)³+u)T + u((1+u)²+1)g ≤ u(1+5u)T + 3ug. If d₂ ≠ 0, then g < u|e₂+r|, so |e₂+r|·(1−3u²) ≤ u(1+5u)T, hence |e₂+r| ≤ u(1+6u)T and |d₂| ≤ u²(1+6u)T.
  - Together |d₁| + |d₂| ≤ (3u²+10u³)T ≤ 3u²(1+4u)T.
- *Conclusion 3.* |l'| ≤ u|h'| is conclusion 1 of `sum_exact`; the multiples of g are (a).
- *Conclusions 4 and 5.* With h = l = 0: s = x, e = 0, t = y, r = 0, e₁ = y, s₂ + e₂ = x + y, e₃ = e₂. As s₂ = RN(s₂+e₂), the last sum gives h' = s₂, l' = e₂. Nothing overflows: |y| ≤ u|x| + g, and x = 0 if g > 2^1000. If x = y = 0 all numbers are 0.

(The constants were compared once with exact fractions. An own test with 800,000 random pairs found at most 2.0·u²T, also near the smallest numbers.)

**Used by.** `unpack_rows`, line 223; `add_lower`, line 362.

**Open.** Nothing.

## `stored_cols` (lines 82-84)

For row i of a block with n columns it gives the number of entries, counted from the first column, that count as stored: n if no list of limits is given, else the smaller of n and limit_i − limit0, but at least 0. This is exact. Assumption: limit_i is the number of stored columns of the whole row, and limit0 is the number of the first column of the block. *Caller:* limit_i is
- the row number plus 1, for stored forms (`elimination/stored_forms.py:508, 550`; `elimination/factor.py:1028`; `assembly/final_system.py:131`): entries up to the diagonal;
- the next multiple of the block size 512 above the row number, for the factor (`elimination/factor.py:369`).

Called at lines 117, 159, 193. `reconstruct` forms the same number itself (289).

## `warp_max` (lines 97-100)

**Assumes.**
- All 32 threads of the group call it. *Caller:* lines 232 and 370; the condition at 231 is the same for all threads.
- The exchange between threads, and a maximum that ignores a NaN if the other number is not one. *Specification: `Common/Assumptions.md`, section 8, N29; for the exchange section 3.*

**Concludes.** One output. Each thread gets the largest of the 32 numbers. **A NaN is skipped without a notice**; the result is NaN only if all are NaN. So the callers must know that no number is NaN, or accept a maximum over the others. In `unpack_rows` a number is NaN only if a word of the target was not finite before. In `add_lower` it can also come from a leaf that is not finite; then bit 4 is set.

**Computes.** Five times: the maximum of the own number and that of the thread whose number differs in one bit (16, 8, 4, 2, 1).

**Why.** After the steps with the bits 16, …, d each thread has the maximum over all threads that agree with it in the other bits. After the last step these are all 32.

**Used by.** `unpack_rows`, line 232; `add_lower`, line 370.

**Open.** Nothing.

## `raise_max` (lines 103-103)

It replaces a number M ≥ 0, held as 64 bits in memory, by the larger of M and v, by an atomic operation on the bits read as a whole number. This is exact for v ≥ 0 and M ≥ 0, also for +∞, because the order of the bits of such doubles is the order of the numbers. A negative v, or −0, would be taken as very large; a NaN as well.
Assumptions: v > 0 and not NaN. *Tests:* lines 233 and 371 (v > 0) and line 366 (v larger than a stored number ≥ 0); a NaN fails them. M ≥ 0: the lists begin with 0 (`elimination/numeric.py:236`, `elimination/factor.py:687, 1011`). They are changed elsewhere only by a power of two (`elimination/factor.py:926`) and by a maximum (`:1103`). Atomic maximum of 64-bit words: *specification, `Common/Assumptions.md`, section 3.* The callers use: whatever the order of the threads, in the end M is at least every v.

## `pack_rows` (lines 111-149)

**Assumes.** Let (h, l) be the pair of part c of entry (r, j) of the input. Row i of the output belongs to input row r_i (r_i = i if no list is given).
- The words of part c of entry (r, j) stand at r·ld + jκ + c in both arrays. *Test* `elimination/stored_forms.py:271`; ld is made at `elimination/stored_forms.py:262-264`.
- Both arrays have the same type, and no conjugation is left to be done (PyTorch can postpone it; the kernel reads the bare memory). *Caller:* the section of `pack_rows` in `elimination/stored_forms.py`. Whether the matrix is complex is read from the high words (`elimination/stored_forms.py:270`).
- Scale 2^s and range 2^b: |s| ≤ 1022 and −1022 ≤ b ≤ 94. *Caller:* s = 92, b = 94 (constants, `elimination/stored_forms.py:42-43, 517`; `elimination/factor.py:1094`); s = b = `bits` at `elimination/factor.py:405`, with `bits` ≤ 92 by the *test* `elimination/factor.py:670` (the value is 90, `elimination/numeric.py:28`).
- The width of the packed row is at least the number n of columns; rows of the output do not overlap, and the output lies in other memory than the input. *Caller:* width = n rounded up to a multiple of 4: `elimination/stored_forms.py:240, 512-518`; `elimination/factor.py:356-360, 391-406`; `elimination/factor.py:978, 1077-1095`.
- The report is read before the result is used. *Caller:* all three calls run on the main stream. The word is read at `elimination/stored_forms.py:523` (after 516), and at `elimination/factor.py:848, 969, 1147`.

Nothing is assumed about the entries.

**Concludes.** Outputs: the words of the packed rows; the two words of the check sum of a row, if asked for; the sum over all rows, if asked for; bit 4. Let n_i be the number of stored columns (`stored_cols`). If there is no report, then for every row i and part c:
1. For j < n_i: h and l are finite, and the place (i, c, j) holds the words of N = y(h·2^s) + y(l·2^s), with |N| ≤ 2^b + 2^(b−1) and |(h+l)·2^s − N| ≤ 1.
2. If the option "exact" is set: (h+l)·2^s = N. *This is used for the factor, `elimination/factor.py:405`.*
3. For n_i ≤ j < width: the place holds the words of 0. The input there is not read, so a bad number there is not noticed.
4. Let σ_i be the sum modulo 2^64, over j < n_i and c, of (odd number of column j)·(check number of the three words). The check sum of row i, if asked for, is a given number plus σ_i. The sum over all rows, if asked for, grows by Σ_i (odd number of row i)·σ_i.

**Not tested:** the imaginary part of a diagonal entry. If its pair is (0, 0), N = 0. The two callers that store Hermitian matrices (`elimination/stored_forms.py:516`, `elimination/factor.py:1093`) must have it 0 for another reason. For the first, the section of `_pack_form` lists the suppliers. For the second it stays 0 in every step before: `unpack_rows` adds a 0, the shift changes only the real part, and `reconstruct` keeps it (conclusion 3 there).

**Computes.** With y(·) and its rest from `nearest_int128`: N as above. Bit 4 is set unless |y(h·2^s)| ≤ 2^b and |y(l·2^s)| ≤ 2^(b−1), and, with "exact", both rests are 0. The check sums are as in conclusion 4.

**Why.** An entry that is not finite gives a y that is not finite, and the comparison fails (`nearest_int128`, 3). Otherwise each y is a whole number and each rounding loses at most 1/2, and nothing if the rest is 0. |N| ≤ 2^94 + 2^93 < 2^95, so `to_words` is exact. One block of 128 threads treats one row; thread t takes the places t, t+128, …; so each place is written once.

**Used by.** `form_pack_rows`, line 486, called by `pack_rows`, `elimination/stored_forms.py:273`. Its calls: `elimination/stored_forms.py:516` (`_pack_form`), `elimination/factor.py:405` (`FactorStore.store`, called at 844 and 958), `elimination/factor.py:1093` (`PackedFront.schur_complement`).

**Open.** Nothing.

## `unpack_rows` (lines 185-239)

**Assumes.** Row i of the call goes to the target row r_i, column j to the target column q_j. For i, j let E = a_i + b_j − s, where a, b are lists of exponents (0 if not given).
- The input consists of packed rows, as `pack_rows`, `pack_piece` or `renumber_entries` have written them. *Caller:* the words come from memory, from a copy on the host, from a file or from another card. *Specification: these keep and move words without change.* In addition check sums are compared: `elimination/numeric.py:247`, `elimination/factor.py:490-493, 1145`, `assembly/final_system.py:190`.
- The packed rows and the target are both real or both complex. The kernel takes the type from the target (`elimination/stored_forms.py:283`), and **no line tests that the words fit to it.** *Caller:* for `elimination/stored_forms.py:591` the section of `Addend.add_into` (`elimination/stored_forms.md`) names who supplies it, for each maker of a form. `assembly/final_system.py:122` tests the size of the panel. In `elimination/factor.py` factor and target get the type of the front (654, 663, 674).
- The r_i are different and lie in the target, and so do the q_j. *Caller:* `elimination/stored_forms.py:591`: positions from the *tests* `elimination/stored_forms.py:537-543`, cut to the block at 565-566; concluded in `elimination/stored_forms.md`: `Addend.__init__` (the places increase strictly) and `Addend.add_into`, conclusion 1. `assembly/final_system.py:127-131`: neighbouring rows and columns, all in the target. The calls with add = 0 have no lists for the target.
- a_i + b_j − s fits into 32 bits. *Caller:* `elimination/stored_forms.py:557-558`: differences of exponents that begin with values from −149 to 1024 (`arith/front.py:100-102`); `Addend.set_units`, conclusion 2 (`elimination/stored_forms.md`), by a count of nested fronts. `assembly/final_system.py:127`: exponents between −511 and 511, by the *test* `assembly/final_system.py:93`.
- With add = 1: each target pair (h, l) has |l| ≤ u|h|, and a target for the low words is given. *Caller:* the target is set to 0 (`elimination/numeric.py:235`; `elimination/factor.py:597, 1035`; `assembly/final_system.py:125`), and after this only this kernel and `add_lower` change it; both keep the property.
- With add = 1: the list of row maxima, if given, holds numbers ≥ 0. *Caller:* as under `raise_max`: the lists begin with 0.
- The report is read before the result is used. *Caller:*
  - `elimination/numeric.py:246`: all work is on one stream; read at `elimination/factor.py:1291` or `elimination/stored_forms.py:523`.
  - `assembly/final_system.py:127`: one stream; read at `elimination/stored_forms.py:854` and `assembly/final_system.py:196`.
  - `elimination/factor.py:875, 881, 944, 1120`: here E = −90, so there is never a report.
  - `elimination/factor.py:1038`: on a side stream, after it has waited for the main stream (1013). Read at 1147, after the wait at 1060.
  - `elimination/factor.py:599`: on a side stream. For the first load the side stream has waited for the main stream, and the main stream waits for it (594, 608) before it goes on. For the later loads: the main stream waits for each load (608), and the word is read after the last one (848, 969). No line erases the bit in between (`Audit/Common/Assumptions.md`, section 8, N27 (e)).

**Concludes.** Outputs: the target pairs; the list of row maxima, if given; the check sum, if given; bit 4. Let N be the number stored in place (i, c, j), and n_i the number of stored columns.
1. *Report.* Bit 4 is set if E < −700 or E > 600 for some entry with j < n_i (with add = 0: for some j < n), whatever N is. The kernel then goes on with E = 0, so it uses N in place of N·2^E.

If there is no report, let (x, y) be the exact pair of N, times 2^E. Then x + y = N·2^E exactly, |y| ≤ u|x|, |x| ≤ 2^695, and:
2. *add = 0.* For j < n_i the target pair becomes (x, y). For j ≥ n_i it becomes (0, 0). If no low target is given (`elimination/factor.py:875, 881`), only x = RN(N)·2^E is kept; these two calls make a proposal.
3. *add = 1.* For j < n_i the target pair (h, l) becomes (h', l') with
   |h' + l' − (h + l + N·2^E)| ≤ 3u²(1+4u)(|h|+|x|) and |l'| ≤ u|h'|, if l' is finite. It is finite if |h| ≤ 2^1000. If (h, l) = (0, 0), then h' + l' = N·2^E exactly. If also N = 0, the pair stays (0, 0).
4. *Row maxima (add = 1).* The number of row r_i is afterwards at least |h_c| + |x_c|, summed over the parts c, for each entry j < n_i of the row, if the h_c are finite. It never gets smaller.
5. All other places of the target are unchanged.
6. *Check sum.* It grows by Σ (odd number of the target row r_i)·(odd number of the target column q_j)·(check number of the three words) over all i, j < n_i, c, modulo 2^64. It depends only on the words, not on E. So a wrong E is not seen by it.

**Computes.** (x₀, y₀) = the pair of `words_to_pair`, x = RN(x₀·2^E), y = RN(y₀·2^E), then `extend_add`. For the maxima: Σ_c RU(|h_c| + |x_c|), added upwards, then the largest over the row (`warp_max`, `raise_max`).

**Why.** x₀ and y₀ are 0 or whole numbers from 1 to 2^95 in modulus. For −700 ≤ E ≤ 600 the scaled numbers lie between 2^(−700) and 2^695, so nothing is lost and |y| ≤ u|x| stays true. The rest is `extend_add` with g = 2^(−1074). One block of threads treats one row, each thread its own columns; as the r_i and the q_j are different, no two threads share a target place.

**Used by.** `form_unpack_rows`, line 504, called by `unpack_rows`, `elimination/stored_forms.py:284`. Its calls: `elimination/stored_forms.py:591` (`Addend.add_into`, called at `elimination/numeric.py:246`, `elimination/factor.py:599, 1038`); `elimination/factor.py:875, 881, 944, 1120`; `assembly/final_system.py:127`; `elimination/stored_forms.py:1002` (`form_to_dense`, only in the self-test `checks/selftest_stage.py:3487`).

**Open.** Nothing.

## `packed_residues` (lines 245-275)

**Assumes.** The call treats M rows of the packed input, places 0 ≤ a < K; K' is the padded length.
- The input rows are packed rows of the factor, as written by `pack_rows`. *Caller:* `elimination/factor.py:805, 809, 935, 1049, 1054`, with the rows from `RowFeed.next` (`elimination/factor.py:498-503`); concluded in `elimination/factor.md`: `RowFeed._issue`, conclusion 1.
- No number N is −2^95 if the conjugate is asked for. *Test* line 130, see `negate_words`.
- The plan was made for three words. *Test* line 513. Its tables are right: *caller,* `ModuliPlan.device_struct`, called at `elimination/stored_forms.py:399`. "Complex" is the mark of the plan itself (`elimination/stored_forms.py:397`).
- K ≤ `plane`; K' is a multiple of 128 and at least K. *Caller:* `elimination/factor.py:494` with 353-357; `elimination/stored_forms.py:393`.
- Four words are read at once, so the first place, `plane`, the row length and the first column must be multiples of 4 words. *Test* line 513 for the last three. The address where the memory begins: *specification, `Common/Assumptions.md`, section 8, L14; source of PyTorch 2.9.1 and documents of NVIDIA*. The rows begin at multiples of 16 bytes from there.
- The output has room for (rows rounded up to 256) × K' bytes in each channel. *Caller:* `elimination/stored_forms.py:392-395`: the cut at 395 gives too few bytes if the memory is too small, and then the change of shape fails.

**Concludes.** The only output is the table of remainders. For each row r < M and each place a < K', part c = 0 holds N = N_ra and part c = 1 holds N' (both 0 for K ≤ a < K'), and N' is replaced by −N' if the conjugate is asked for. For each modulus p of the plan the bytes at place r·K' + a of its channels are numbers from −⌊p/2⌋ to p−1−⌊p/2⌋, congruent modulo p to
- N (kind 0); N + jN' and N − jN' (kind 1, j² ≡ −1); N, N', N + N' (kind 2).

Rows from M on are not written. They hold any bytes; nobody uses the products with them. The kernel sets no bit of the fault word.

**Computes.** The words of four neighbouring entries are read. For a ≥ K they are replaced by the words of 0. `negate_words` gives −N'. `emit_residues` gives the bytes. No step rounds.

**Why.** Thread t = 32w + v of block (x, y) treats row 4x + w and the places 4(v + 32(4y + d)) + (0, 1, 2, 3) for d = 0, …, 3. Over all threads and blocks each (r, a) with r < M, a < K' comes exactly once (an own count for four sizes agrees). The rest is `emit_residues` with W = 3.

**Used by.** `form_packed_residues`, line 515, called by `packed_residues`, `elimination/stored_forms.py:396`. Its calls: `elimination/factor.py:805, 809` (pivot rows), 935 (kept rows), 1049, 1054 (Schur complement).

**Open.** Nothing.

## `reconstruct` (lines 281-310)

**Assumes.** b = `bits` of the factor, b ≥ 0 (it is 90, *caller* `elimination/numeric.py:28`), B = number of bits of the plan. For the entry (i, j), N is a whole number, or N + iN' for a complex matrix.
- The bytes at place i·(row length) + j of each channel are the remainders 0..p−1 of N, or of the combinations for kinds 1 and 2 that `accumulate_digits` names. *Caller:* `ResidueSum.accumulate`, `elimination/stored_forms.py:358-372`. Its section (`elimination/stored_forms.md`) concludes it, for all j < n_i: with `tile_lim` tiles above the diagonal are left out, and n_i leaves out the same entries.
- |N|, |N'| ≤ 2^(2b). *Caller:* N is a sum of products Σ_k N_ik·s_k·conj(N_jk) over some columns k of the factor, s_k = ±1. If the square sums of the rows i and j are at most 4^b, then |N| ≤ 4^b by Cauchy-Schwarz. *Tests* of the square sums: `elimination/factor.py:847, 968, 1134`, read at 848, 969, 1147. For both rows this is concluded in `elimination/factor.md`: `PackedFront.pivot_tiles`, conclusion 1, `PackedFront.rows_of_x`, conclusion 3, and `PackedFront.conclude`, conclusion 2. For the calls at 814 and 943 the test comes after the call; if it fails, nothing of the front is used.
- 2b ≤ B, and the target has the shape of the sum. *Test* `elimination/stored_forms.py:378-379`.
- α = −1. *Caller:* `elimination/factor.py:814, 943, 1064`. (Any ±2^g with 2b − 1022 ≤ g ≤ 700 would do.)
- The plan passed its tests and its tables are right. *Test* `arith/residue_product.py:135-143`; *caller* `ModuliPlan.device_struct`.
- The row length of the remainders and the distance of the channels are multiples of 4. *Caller:* `elimination/stored_forms.py:352-353, 381`: multiples of 256.
- The report is read before the result is used. *Caller:* main stream; read at `elimination/factor.py:848, 969, 1147`.

**Concludes.** Outputs: the target pairs, bit 2. n_i is the number of columns, or, if limits are given, the smaller of this number and limit_i − limit0. If there is no report, then for each i, each j < n_i and each part, with the old pair (h, l), the new pair (h', l') and Z = αN·4^(−b) (N' for the imaginary part): if h' is finite, then h, l, l' are finite and
1. |h' + l' − (h + l + Z)| ≤ (6/5)u²|h'| + 2^(−151)·(2.01|Z| + |h| + |l|);
2. |l'| ≤ u|h'|;
3. if N = 0 and h = l = 0, then h' = l' = 0. (So the imaginary part of a diagonal entry stays 0.)

If |h|, |l| ≤ 2^1000, then h' is finite. A pair that is not finite gives a result that is not finite, **without a report**. The callers notice it later: in the remainder that must be below the shift (`elimination/factor.py:1148`), or at line 130 when the pair is packed (`elimination/factor.py:1093`).
Entries with j ≥ n_i are neither read nor changed. The third word that `crt_finish` offers is dropped; conclusion 1 already counts this.

**Computes.** Z exactly as a sum of digits (`accumulate_digits`), then `crt_finish` with the bound 4^b(1 + 2^(−40)), which is a double, and the scales α·2^(−b) and 2^(−b).

**Why.** `accumulate_digits` gives digits whose sum is congruent to N modulo the product P. `crt_finish` with |N| ≤ 2^(2b) ≤ 2^B gives 1 and 2; its bound is at most 2^B(1 + 2^(−40)). For 3: the right side of 1 is (6/5)u²|h'|, and with 2 this gives |h'|(1−u) ≤ (6/5)u²|h'|, so h' = 0. One thread treats 4 (complex: 2) neighbouring entries; thread number t belongs to row ⌊t/G⌋ and group t mod G of the G groups of a row, so each entry comes once.

**Used by.** `form_reconstruct`, lines 526-533, called by `ResidueSum.reconstruct`, `elimination/stored_forms.py:380`. Its calls: `elimination/factor.py:814, 943, 1064`.

**Open.** Nothing.

## `add_lower` (lines 333-372)

**Assumes.** The leaf is a Hermitian matrix C of order n, given by pairs (x₀, y₀) in its lower triangle. Row i goes to the target position p_i and has the exponent a_i. E = a_i + a_j.
- Part c of entry (i, j) of the leaf stands at (i·n + j)κ + c in both arrays (without low words y₀ = 0). *Caller:* `elimination/numeric.py:183-188` tests the shape and makes the arrays contiguous; `elimination/stored_forms.py:302` passes n as row length. Target: *test* `elimination/stored_forms.py:298`.
- The p_i are different and lie in the target. *Caller:* `elimination/numeric.py:200, 242`: places of the leaf's unknowns in the sorted list of the front. The unknowns of a leaf are different (*test* `elimination/symbolic.py:48`) and belong to the front that names the leaf (`elimination/symbolic.py:66-82, 95-96, 122`). Concluded on `elimination/symbolic.md`: `symbolic_fronts`, conclusions 1 to 3; the section of `add_leaf_block` (`elimination/stored_forms.md`) lists the tests.
- a_i + a_j fits into 32 bits. *Caller:* `elimination/numeric.py:209, 242`, exponents from −149 to 1024, raised at most to exponents of the same kind (213-230).
- Let g = 2^(max(E, 0) − 1074), with E of this place. The old target pair (h, l) consists of multiples of g, and |l| ≤ u|h|. *Caller:* the target begins with 0 (`elimination/numeric.py:235`). All leaves are added before the stored forms (241-246). The exponent is minus a number of the target row, so at one place E is the same for all leaves. Conclusion 2 keeps the property.
- The list of row maxima holds numbers ≥ 0. *Caller:* `elimination/numeric.py:236`.
- Line 366 reads the maximum of another row without an atomic operation while other blocks may raise it. Each of the two 32-bit halves of the number read is a half of a value that the word has held. *Specification: `Common/Assumptions.md`, section 8, L20; by the CUDA guides such a read is a single instruction, and no other thread can access the place during an atomic operation, so the number read is even a whole value that the word has held.* The bound that follows from it is under Why.
- The report is read before the result is used. *Caller:* `elimination/numeric.py:295` is followed by `pack_form` and its test `elimination/stored_forms.py:523`; `elimination/numeric.py:318` by `elimination/factor.py:1291` or by `pack_form` (339). All on one stream.

**Concludes.** Outputs: the target pairs, the row maxima, bit 4. If there is no report:
1. |E| ≤ 600 for all pairs i ≥ j. All words of the leaf that are read are finite. The imaginary parts of the diagonal of the leaf are 0, in both words.
2. For i ≥ j let z = C_ij·2^E. If p_i ≥ p_j, the target place (p_i, p_j) gets z added, else the place (p_j, p_i) gets the conjugate of z. So only the lower triangle of the target changes. With x = the high word of a part of z: |h' + l' − (h + l + that part of z)| ≤ 3u²(1+4u)(|h|+|x|), |l'| ≤ u|h'|, h' and l' are multiples of g, if l' is finite. It is finite if |h| ≤ 2^1000; |x| < 10^200.
3. If (h, l) = (0, 0), the new pair is exactly z. If z = 0 too, the pair stays (0, 0).
4. The maximum a_r of the target row r satisfies (1 + 2^(−20))·a_r ≥ Σ_c (|h_c| + |x_c|) for each of these additions in row r, if the h_c are finite. It never gets smaller.
5. All other places are unchanged. The upper triangle of the leaf is not read.
6. The two added words of each part, x = x₀·2^E and y = y₀·2^E up to the sign, are multiples of g, and |y| ≤ u|x| + g. `eliminate_fronts.assemble` takes this of a plain leaf.

**Computes.** f = 2^E (or E = 0 after a report); x = RN(±x₀f), y = RN(±y₀f), with the sign − for the imaginary part if p_i < p_j; then `extend_add`. Bit 4 is set unless |E| ≤ 600, |x| < 10^200, x = 0 only if x₀ = 0 and else |x| ≥ 10^(−280), the same for y, |y₀| ≤ RU(u|x₀|), and x₀ = 0 for the imaginary part of a diagonal entry.

**Why.** The tests fail for a NaN or an infinite word. A scaled word that is not 0 has modulus at least 10^(−280) > 2^(−1022), so x = ±x₀2^E and y = ±y₀2^E exactly. |y₀| ≤ RU(u|x₀|) ≤ u|x₀| + 2^(−1074), hence |y| ≤ u|x| + g; and x, y are multiples of g. So `extend_add` applies. On the diagonal x₀ = 0 forces y₀ = 0. As the p_i are different, no two threads share a place.
For 4: line 366 reads the stored maximum while other threads may raise it, without an atomic operation. It only grows, so an old value does no harm. If the card read its two halves at different moments, the number read could be too large, but at most by the factor 1 + 2^(−20), since the upper half has 20 bits of the fraction. This needs that no maximum is subnormal. Without a report each one is 0 or at least 2^(−983): x, y and the target are multiples of 2^(−983) there, because a scaled word that is not 0 has modulus at least 10^(−280). The users multiply by 4u² in place of 3u² (`elimination/factor.py:1280`, `elimination/numeric.py:335`), which pays for it.

**Used by.** `form_add_lower`, line 556, called by `add_leaf_block`, `elimination/stored_forms.py:301`, called at `elimination/numeric.py:242`.

**Open.** Nothing.

## `renumber_entries` (lines 379-416)

**Assumes.** The old form has order n and whole numbers N_ab, a ≥ b. Put N_ab = conj(N_ba) for a < b. π gives for each new position the old one, σ for each new position a sign.
- π is a permutation and σ_r = ±1. *Tests* `elimination/stored_forms.py:642, 655`, with 647, 653, 656.
- The old form is complete, with all its rows (*caller:* `form_to_dict`); its panels have equal width, a multiple of 4 if there are several, only the last one may be narrower; the planes of a panel have the width rounded up to a multiple of 4. *Tests* `elimination/stored_forms.py:614` (one card), 643, 650, 664. That the last panel is not wider: *caller* `StoredForm.layout`, `elimination/stored_forms.py:234`.
- No N_ab is −2^95. *Tests* lines 130 and 456, see `negate_words`.
- Real or complex is right. *Caller:* read from the length of the first panel, `elimination/stored_forms.py:646`; a panel has 3κ planes.
- The new rows lie in other memory. *Caller:* `elimination/stored_forms.py:672-673`.

**Concludes.** Outputs: the new packed rows and two check sums. The new entry (r, s), s ≤ r, for the rows and columns of the call, is exactly σ_r·σ_s·N_(π(r),π(s)), or its conjugate if the option "conjugate" is set. All places of a row behind the diagonal, and the padding, hold 0. The first sum grows by the check sum of the old entries read, the second by that of the new entries. |N| does not change. The kernel sets no bit. The caller compares the first sum with the stored one (`elimination/stored_forms.py:682`) and stops if they differ.

**Computes.** With a = π(r), b = π(s) the stored entry at (max(a,b), min(a,b)) is read. Both parts are negated if σ_rσ_s = −1. The imaginary part is negated once more if a < b, and once more if "conjugate" is set. Two negations cancel. No step rounds.

**Why.** If a < b, the stored number is N_ba = conj(N_ab), so the imaginary part changes its sign. The rest is `negate_words`. (An own test of the rule for a matrix of order 5 agrees, for both values of the option.)

**Used by.** `form_relabel`, line 565, called by `relabel_form`, `elimination/stored_forms.py:674`, called at `elimination/numeric.py:179`.

**Open.** Nothing.

## `pack_piece` (lines 424-468)

**Assumes.** The piece is a rectangle of a Hermitian matrix. Its row i has position a_i in the sorted form, its column j position b_j. e are the exponents of the form, s = 92.
- Part c of entry (i, j) stands at i·ld + jκ + c in both arrays (without low words l = 0). *Caller:* `elimination/stored_forms.py:706` makes the arrays contiguous; the shape is tested at 758.
- The positions are parts of one permutation, so they are different. A piece is a square on the diagonal, of which only j ≤ i is used, or lies strictly below it. *Caller:* `elimination/stored_forms.py:721-723, 846-847`; *test* 731-733.
- No place of the form gets two entries, and before the first piece all places hold the words of 0. *Test* `elimination/stored_forms.py:735-736`; 811-812.
- The panels have the width 8192 (complex: 4096), the last one the rest. The tables with the address of each panel, its first row and the row number of each position on this card (−1 for another card) are right. *Caller:* `elimination/stored_forms.py:724, 809-818, 848`.
- The range is 2^b with b = 94. *Caller:* the constant `RANGE_BITS`, `elimination/stored_forms.py:43`, passed at 849; s = `GRID_BITS` = 92 is passed there too.
- s − e_a − e_b fits into 32 bits. *Caller:* `elimination/stored_forms.py:766-797` (from −149 to 1024, then raised), and `assembly/final_system.py:93, 188` (at most 512 in modulus, then raised at `elimination/stored_forms.py:797`).
- The report is read before the result is used. *Caller:* one stream, read at `elimination/stored_forms.py:854`.

**Concludes.** Outputs: the words of the places of the piece, the check sum, bit 4. If there is no report, then for each entry (i, j) that is used and whose row belongs to this card, with a = a_i, b = b_j, E = 92 − e_a − e_b:
1. |E| ≤ 900, and h, l are finite.
2. If a ≥ b, the place (a, b) holds the words of N = y(h·2^E) + y(l·2^E) for each part. If a < b, the place (b, a) holds these numbers with the imaginary part negated. So the form holds the matrix entry or its conjugate, as it must.
3. |N| ≤ 2^94 + 2^93, and |(h+l)·2^E − N| ≤ 1 for each part.
4. On the diagonal (a = b) the imaginary N is 0. A small imaginary part that rounds to 0 is not reported; it is within the error of 3.
5. The check sum grows by the difference between the new words and the words of 0.

Other places are unchanged. Entries whose row belongs to another card are skipped, also for the test; that card treats them.

**Computes.** As in `pack_rows`, with the scale ±2^E: the sign − for the imaginary part if a < b. Bit 4 is set unless |E| ≤ 900, |y(h·2^E)| ≤ 2^94, |y(l·2^E)| ≤ 2^93, and N = 0 for the imaginary part on the diagonal. After |E| > 900 the kernel goes on with E = 0.

**Why.** As for `pack_rows`: `nearest_int128` loses at most 1/2 in each of the two numbers, and a number that is not finite fails the comparison. y(−t) = −y(t), so the order of negating and rounding does not matter. One group of 32 threads treats one row and 256 columns, each thread every 32nd column, so each entry comes once (an own count for three sizes agrees).

**Used by.** `form_pack_piece`, line 575, called by `form_from_pieces`, `elimination/stored_forms.py:845`. Its calls: `elimination/numeric.py:172, 176`; `assembly/final_system.py:186, 204, 573`.

**Open.** Nothing.

## Other functions

"Check sum" means: the function serves only the check sums. "Start" means: the function chooses the real or the complex kernel and the number of threads, and passes its arguments on in the same order (compared by reading). It returns 0, or 1 if the card refused the start (*specification: `Common/Assumptions.md`, section 8, N2*); then `ensure_ok` (`arith/residue_product.py:281-282`) raises an error that nobody in the elimination catches.

| function, lines | kind | remark |
|---|---|---|
| `is_zero_words` 35 | check sum | tests for the words of 0; part of `check_rows` |
| `word_hash` 46-49 | check sum | the three words times fixed odd numbers, modulo 2^64; the same numbers stand at `elimination/stored_forms.py:51-54` |
| `block_total` 87-95 | check sum | sum modulo 2^64 over the threads of a block, on thread 0 |
| `check_rows` 154-179 | check sum | forms the check sum of the rows of the factor again and tests that the places behind the stored ones hold 0; bit 16. One changed word among those that are used is always found; the places between the last column and the padded width are not looked at, and nobody uses them. It can only refuse. It runs on side streams (`elimination/factor.py:464-493`); its report is read as in `unpack_rows` |
| `diag_probe` 314-326 | proposal (vector test) | corrects the diagonal in a product with a random vector. The test `elimination/factor.py:1141, 1151` can only refuse, also for NaN |
| `launch` 472-475 | start | starts a kernel and returns its status |
| `form_pack_rows` 481-488 | start | `pack_rows`, one block for each row |
| `form_check_rows` 490-496 | start | `check_rows` |
| `form_unpack_rows` 498-507 | start | `unpack_rows` |
| `form_packed_residues` 509-517 | start | `packed_residues`; returns 4 if the plan is not for three words, or if the first column, the plane or the row length is not a multiple of 4 |
| `form_reconstruct` 519-535 | start | `reconstruct` for L = 4, 5 or 6 digits; returns 3 for other L. (For 2b = 180, L is 5 or 6.) |
| `form_diag_probe` 537-542 | proposal (vector test) | starts `diag_probe` |
| `form_copy_rect` 544-550 | start | copies a rectangle of bytes in the order of the stream (library function of CUDA), and nothing else; returns the status of CUDA. Used at `elimination/stored_forms.py:292` for words on the host |
| `form_add_lower` 552-558 | start | `add_lower` |
| `form_relabel` 560-567 | start | `renumber_entries` |
| `form_pack_piece` 569-577 | start | `pack_piece`, blocks of 8 rows and 256 columns |
