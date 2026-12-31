# arith/kernels/residue_product.cu

The file forms C + α·A·Bᵀ, or C + α·A·B* for complex matrices, without rounding inside the sums; it works with the rows of A and the rows of B. Each row x of a factor is replaced by integers N ≈ 2^s·x. For each of a list of small moduli p ≤ 256 the remainders of N are stored as bytes. Other files add up the products of these bytes. Then the integer Σ N_k·N'_k is found again from its remainders and is added to C as a sum of two doubles. The file also gives upper bounds for the 2-norm of each row and for what was lost when 2^s·x was replaced by N.

The results go to `arith/residue_product.py`, and from there to the products of balls (`arith/balls.py`) and to the eliminations (`arith/front.py`, `elimination/factor.py`). `elimination/kernels/factor.cu` includes this file and calls `nearest_int128`, `emit_residues`, `accumulate_digits` and `crt_finish`.

**Numbers.** u = 2^(−53). RN is rounding to nearest, RU rounding upwards. NaN is "not a number". 10^105 stands for the double next to it, which is a little smaller. A line number without a file belongs to this file.

**Rows.** A row has positions a = 0, …, n_vals−1. In a complex matrix the real and the imaginary part of entry k are the positions 2k and 2k+1. Position a holds a pair (h_a, l_a) that stands for x_a = h_a + l_a; without a low part l_a = 0. e_a = ±p_k is its inner exponent (0 if none is given), s_i is the exponent of row i. The *weighted norm* of the row is the root of Σ_a (|h_a|+|l_a|)²·4^(e_a).

**Plan.** A list of moduli, each with a kind (kind 0: real matrices, one channel; kinds 1 and 2: complex matrices, two and three channels), their product P, its number of bits B, the number L of digits of P to the base 2^38, a number W of 32-bit words, and tables. It is made at `arith/residue_product.py:125-199` and handed to the kernels by value.

**Fault word.** One 32-bit word on the card. A kernel that finds a failed test sets a bit in it by an atomic operation and goes on; so two kernels on two streams do not erase each other's bits. All kernels here run on the current stream of the caller (`arith/residue_product.py:273-274`). This page concludes "the result is right, or the bit is set". In Python the word is also changed in separate steps, at `arith/balls.py:1020`, `:1146` and `arith/front.py:147`. By reading, these steps run only where all kernels that set bits stand on one stream, so they do not erase a bit. `elimination/factor.py`, which has several streams, does not reach them (`Audit/Common/Assumptions.md`, section 8, N27 (e)). The report at `arith/residue_product.py:390` goes to another word, `'torch'`, which no kernel writes to. The word is read at `arith/residue_product.py:252-259`.

## `nearest_int128` (lines 49-60)

**Assumes.**
- f = 2^t or −2^t with −1022 ≤ t ≤ 1023. *Caller:*
  - lines 353 and 356 (`row_integers`): t = s_i + e_a, and |t| ≤ 980 by the tests at line 304 and at `arith/residue_product.py:390`. If one of these fails, a bit is set and nothing is claimed.
  - `elimination/kernels/factor.cu:129`: t = 92, or t = the number of bits of the factor, at most 92 (`elimination/stored_forms.py:516-517`, `elimination/factor.py:405, 670, 1093-1094`).
  - `elimination/kernels/factor.cu:455`: |t| ≤ 900. *Test:* `elimination/kernels/factor.cu:442`, which otherwise reports bit 4 and puts t = 0. Here f = −2^t occurs.
- Rounding to an integer goes to the nearest one, ties to the even one. An integer below 2^63 in modulus is converted without error. *Specification: CUDA.*

Nothing is assumed about x.

**Concludes.** Outputs: the returned 128-bit word v and the two doubles rest and y.
1. If y is a number with |y| ≤ 2^124, then x is finite, y is an integer, v = y mod 2^128, and |x·f − y| ≤ |rest| ≤ 1/2. If moreover rest = 0, then x·f = y exactly.
2. If |x·f| ≤ 2^124, then |y| ≤ 2^124.
3. If x is not finite, or if x·f is rounded to ±∞, then y is not finite and rest is NaN.

For 2^124 < |y| < ∞ nothing is claimed about v, although rest is 0 there. So the caller must bound x·f or y. Line 311 does this for lines 353 and 356. `elimination/kernels/factor.cu:130, 456` test y itself; the bounds there are at most 2^94, and a NaN fails.

**Computes.** The integer nearest to x·f, as a 128-bit word, and a bound for the distance.
- q = RN(x·f), and y = q rounded to an integer.
- rest = RN(q − y). But if |q| < 2^(−400) and x ≠ 0, then rest = 2^(−400).
- y₁ = RN(y·2^(−63)) rounded to an integer, y₀ = RN(y − y₁·2^63), v = (y₁·2^63 + y₀) mod 2^128.

**Why.** If |q| < 2^(−400) and x ≠ 0, then |x·f| < 2^(−400) = rest and y = 0. Otherwise x·f is 0 or not below 2^(−401) in modulus. So multiplying by a power of two loses nothing, and q = x·f. If |q| ≥ 2^52, then q is an integer, y = q and rest = 0. If |q| < 2^52, then q − y is a multiple of the last place of q and at most 1/2 in modulus, so it is a double and rest = q − y.
Let |y| ≤ 2^124. Then y·2^(−63) is exact and |y₁| ≤ 2^61. If |y| ≤ 2^62, then y₁ = 0 and y₀ = y. Otherwise y − y₁·2^63 is at most 2^62 in modulus and a multiple of the last place of y, which is at least 2^10; so it is a double. Both halves are below 2^63 in modulus.

**Used by.** `arith/kernels/residue_product.cu:353, 356` (`row_integers`); `elimination/kernels/factor.cu:129` (`pack_rows`) and `:455` (`pack_piece`).

**Open.** Nothing.

## `emit_residues` (lines 86-123)

**Assumes.**
- The plan was made for the same number W of words, and W is 2, 3 or 4. *Caller:* line 373: W is chosen from the plan at lines 501-506, and `arith/residue_product.py:401` gives only 2, 3 and 4. `elimination/kernels/factor.cu:273`: W = 3; *test* `elimination/kernels/factor.cu:513`.
- 2 ≤ p ≤ 256 for each modulus, and there are at most 48. *Test:* `arith/residue_product.py:137`; the lists at `arith/residue_product.py:51-53` hold only numbers ≥ 2.
- The tables of the plan are right: 2^32/p rounded up to an integer; the weights 256^i mod p for 0 ≤ i < 4W; for kind 1 a number j with j² ≡ −1 mod p and the weights j·256^i mod p; and the added constants given under Computes. *Caller: `ModuliPlan.device_struct`, `arith/residue_product.py:154-199`, whose section concludes it.*
- All kinds are 0 for a real matrix, and 1 or 2 for a complex one. *Caller:* line 373: *test* `arith/residue_product.py:373`. `elimination/kernels/factor.cu:273`: `elimination/stored_forms.py:397` passes the mark "complex" of the plan itself. The kinds come from `arith/residue_product.py:73, 81`.
- The places written begin at multiples of 4 bytes and belong to no other thread. *Caller:* lines 374-375 and `elimination/kernels/factor.cu:273`: the padded row length is a multiple of 128 (`arith/residue_product.py:381`, `elimination/stored_forms.py:393`), and each thread takes other places (`rp_residues`).

Nothing is assumed about the integers.

**Concludes.** Output: for each modulus one word of four bytes in each of its channels. Nothing else is written, and no bit is set.
Let N_e be the number that the W words of entry e = 0, 1, 2, 3 form to the base 2^32, minus 2^(32W−1); for a complex matrix N'_e is made in the same way from the second part. Then byte e, read as a number from −128 to 127, lies between −⌊p/2⌋ and p−1−⌊p/2⌋, and modulo p it is congruent to
- N_e for a real matrix;
- N_e + j·N'_e in the first and N_e − j·N'_e in the second channel, for kind 1;
- N_e, N'_e and N_e + N'_e in the three channels, for kind 2.

All cases of W and of the kind are covered.

**Computes.** With O = 2^(32W−1), b_i the bytes of N+O, b'_i those of N'+O, and w_i, w'_i the two lists of weights:
- X = Σ b_i·w_i + g, for real matrices and for the first two channels of kind 2 (there with b'_i in the second); X = Σ b_i·w_i + Σ b'_i·w'_i + g for the first channel of kind 1 (for the third channel of kind 2 the same with w_i in place of w'_i); X = Σ b_i·w_i − Σ b'_i·w'_i + g for the second channel of kind 1.
- g is ⌊p/2⌋ plus the remainder that makes up for O: that of −O, −(1+j)·O, −2·O or (j−1)·O. In the last case p·⌈2^20/p⌉ is added.
- X mod p = X − ⌊X·m/2^32⌋·p with m = ⌈2^32/p⌉. The byte is X mod p − ⌊p/2⌋.

**Why.** There are at most 16 bytes b_i ≤ 255 and weights ≤ 255, so each sum is at most 1,040,400. In the difference, g ≥ 2^20 = 1,048,576. So 0 ≤ X ≤ 2,089,614 < 2^21 in all cases. The operations are exact modulo 2^32, so they give X itself.
m = (2^32+r)/p with 0 ≤ r < p ≤ 256, so X·m/2^32 = X/p + (X·r/2^32)/p, and X·r < 2^29. The second term is below 1/p, hence ⌊X·m/2^32⌋ = ⌊X/p⌋.
By the choice of g, X is congruent to the number claimed plus ⌊p/2⌋.

**Used by.** `arith/kernels/residue_product.cu:373` (`row_integers`); `elimination/kernels/factor.cu:273` (`packed_residues`). The sums of products (`arith/residue_product.py:286-318`, `elimination/stored_forms.py:306-339`) need that each byte is at most 128 in modulus.

**Open.** Nothing.

## `accumulate_digits` (lines 146-180)

**Assumes.**
- The digits are 0 on entry. *Caller:* lines 408-412; `elimination/kernels/factor.cu:291`.
- For each modulus p, the bytes at the place of entry v are numbers r with 0 ≤ r < p. For one integer X_v (real matrix) or one complex integer X_v + i·Y_v they satisfy, modulo p: r ≡ X for kind 0; r₀ ≡ X + jY and r₁ ≡ X − jY for kind 1; X ≡ r₀ − r₁ and Y ≡ r₂ − r₀ − r₁ for kind 2. *Caller:* line 413: from `modular_tile`, `arith/residue_product.py:416-440`; its section gives the sums of the products of the stored remainders, and step 1 under `crt_tile` on the same page shows that they have this form. `elimination/kernels/factor.cu:292`: from `ResidueSum.accumulate`, `elimination/stored_forms.py:358-372`, whose section concludes exactly this.
- The moduli have no common factor in pairs. *Test:* `arith/residue_product.py:135-136`.
- The sum of p·(kind+1) over the moduli is below 2^15, and L ≤ 7. *Tests:* `arith/residue_product.py:140, 143`.
- P < 2^(38 L), so that L digits to the base 2^38 hold every number below P (the plan of `arith/residue_product.py`).
- The table holds the digits to the base 2^38 of weights w with 0 ≤ w < P. For each modulus w ≡ 0 modulo all the other moduli. Modulo p itself w ≡ 1 for kinds 0 and 2; for kind 1 it is ≡ 1/2 for X and ≡ 1/(2j) for Y. *Caller: `ModuliPlan.device_struct`, `arith/residue_product.py:183-193`, whose section concludes it. For kind 1 the numbers 2 and j have inverses, since p is odd (`arith/residue_product.py:52`) and j·(−j) ≡ 1.*
- All kinds are 0 in the form for real matrices, and 1 or 2 in the form for complex ones. *Caller:* the form is chosen by the mark "complex" of the plan itself, `arith/residue_product.py:446, 463` and `elimination/stored_forms.py:377, 381`.
- Four entries for real, two for complex matrices, at a place that is a multiple of 4 or 2 bytes. *Caller:* lines 401-405; `elimination/kernels/factor.cu:284-287`.

**Concludes.** Output: the array of digits, for each entry v and each part. Nothing else is changed.
For the real part of entry v the digits S_0, …, S_(L−1) are integers with 0 ≤ S_l ≤ (2^15−1)(2^38−1) < 2^53, and Σ_l S_l·2^(38l) ≡ X_v mod P. For the imaginary part the same holds with Y_v. No step rounds.
Entries do not influence each other. If the bytes of one entry are not of the kind assumed (a place that nobody asked for), only its own digits are without meaning.
*One wrong modulus.* If the bytes for one modulus p₀ are any numbers r with 0 ≤ r < p₀, the bounds for S_l stay true, and the congruences hold modulo P/p₀.

**Computes.** S_l = Σ over the moduli of c·d_l, where d_l is digit l of the weight, and c = r for kind 0; c = r₀+r₁ and r₀+p−r₁ for kind 1; c = r₀+p−r₁ and r₂+2p−r₀−r₁ for kind 2. Each term is added with one rounding, which here is exact.

**Why.** For kind 1, r₀+r₁ ≡ 2X and r₀−r₁ ≡ 2jY. So in all cases c·w is congruent to X (or Y) modulo p, and to 0 modulo the other moduli. The sum is congruent to X (or Y) modulo each modulus. As they have no common factor in pairs, it is so modulo P. The term of p₀ is congruent to 0 modulo all other moduli, whatever c is; so a wrong c there leaves the congruence modulo P/p₀.
In all cases 0 ≤ c ≤ p·(kind+1) − 1. So the c add up to at most 2^15 − 1. As d_l ≤ 2^38 − 1, all partial sums are integers from 0 to (2^15−1)(2^38−1), which is less than 2^53.

**Used by.** `arith/kernels/residue_product.cu:413` (`crt_entries`); `elimination/kernels/factor.cu:292` (`reconstruct`).

**Open.** Nothing.

## `crt_finish` (lines 186-218)

**Assumes.**
- a_0, …, a_(L−1) are integers with 0 ≤ a_l ≤ (2^15−1)(2^38−1), and Σ a_l·2^(38l) ≡ N mod P for an integer N with |N| ≤ 2^B. *Caller:* line 427, by `accumulate_digits` at line 413; for |N| see `crt_entries`. `elimination/kernels/factor.cu:304`, by the call at `elimination/kernels/factor.cu:292`; there |N| ≤ 2^(2b) ≤ 2^B, see Assumes of `reconstruct` on the page of `elimination/kernels/factor.cu`. The rows used have a norm of at most 1 by `PackedFront.pivot_tiles`, conclusion 1, `PackedFront.rows_of_x`, conclusion 3, and `PackedFront.conclude`, conclusion 2 (page of `elimination/factor.py`, with proofs there).
- P ≥ 2^(B+9)·(1+2^(−20)), and 2 ≤ L ≤ 7. *Tests:* `arith/residue_product.py:137-143`.
- The table holds the digits of P to the base 2^38; so P < 2^(38 L). *Caller: `ModuliPlan.device_struct`, `arith/residue_product.py:194-195`.*
- The three stored quotients are finite and ≥ 0. *Caller: `ModuliPlan.device_struct`, `arith/residue_product.py:196-197`: rounded quotients of integers ≥ 0 by P.* So q ≥ 0, and the subtraction of q·P is exact. How close they are to the true quotients does not matter.
- bound ≤ 2^B·(1+2^(−40)), or NaN. *Caller:* line 422, see `crt_entries`. `elimination/kernels/factor.cu:294`: the bound is 2^(2b)·(1+2^(−40)), and 2b ≤ B by the *test* at `elimination/stored_forms.py:379`.
- sc1 = ±2^g₁ and sc2 = 2^g₂ are finite doubles with g₁ ≥ −1022 and g₁+g₂ ≥ −1022. *Caller:* lines 414 and 421: g₁ ≥ −501 and g₁+g₂ ≥ −981, see `crt_entries`. `elimination/kernels/factor.cu:293`: the factor is −1 and both exponents are −b ≥ −92.

Nothing is assumed about the addends c_hi and c_lo.

**Concludes.** Outputs: the returned mark (0 or 1), the doubles out_hi, out_lo, out_3, and the array a, which is overwritten and not read again.
Put Z = N·sc1·sc2 and A = 2.01·|Z| + |c_hi| + |c_lo|. If the mark is 0 and out_hi is finite, then c_hi, c_lo, out_lo and out_3 are finite, and
1. |out_hi + out_lo + out_3 − (Z + c_hi + c_lo)| ≤ 121·u³·A;
2. |out_hi + out_lo − (Z + c_hi + c_lo)| ≤ (6/5)·u²·|out_hi| + 2^(−151)·A;
3. |out_lo| ≤ u·|out_hi|, and out_hi = RN(out_hi + out_lo).

If the mark is 0, c_hi and c_lo are at most 2^1000 in modulus, and |N·sc1| and |Z| are at most 2^900, then out_hi is finite.
If the mark is 1, nothing is claimed; both callers then set bit 2. An output that is not finite with mark 0 is not reported.
*One wrong modulus is always noticed.* Let all assumptions hold, but Σ a_l·2^(38l) ≡ N only modulo P/p₀ for one modulus p₀, and not modulo P. Then the mark is 1.

**Computes.** N, found again from its remainder modulo P and its size, times sc1·sc2, plus the addend.
- q = the integer nearest to (Σ a_l·2^(38l))/P, computed roughly from the three highest digits (two if L = 2). The mark becomes 1 unless |q| < 2^15. q is only a proposal; the test of h below decides.
- a_l is replaced by a_l − q·(digit l of P). Then for l = 0, …, L−2: c = the integer nearest to a_l/2^38, a_l is lowered by c·2^38, and a_(l+1) is raised by c. If 0 ≤ q < 2^15, all this is exact.
- (h, m, r) starts as (a_(L−1)·2^(38(L−1)), 0, 0). Adding a number x means: h + x is replaced by its rounded value and an exact error; this error is added to m in the same way; the error of this second sum is added to r with rounding. The numbers a_l·2^(38l) are added for l = L−2, …, 0.
- The mark becomes 1 unless |h| ≤ bound. This also happens if h or bound is NaN.
- h, m and r are multiplied by sc1 and then by sc2. Then c_hi and c_lo are added in the same way.
- m + r = m' + t₁, h + m' = h' + t₂, t₂ + t₁ = g + out_3, h' + g = out_hi + out_lo; in each equation the first number on the right is the rounded sum, the second its exact error.

**Why.** `sum_exact` is used in this form (its section on the page of `exact_arith.cuh`): a finite sum has finite summands; if the error e is finite, then sum + e is exact and |e| ≤ u·|sum|; if the sum is finite and the second summand is below the largest double, then e is finite. A rounded sum of two doubles has a relative error ≤ u, also near 0.

*Step 1, the digits.* If |q| < 2^15 fails, also for NaN, the mark is 1. Let it hold. q is an integer, made from numbers ≥ 0, so 0 ≤ q ≤ 2^15−1. Put M = (2^15−1)(2^38−1) = 2^53 − 2^38 − 2^15 + 1. Both a_l and q·(digit l of P) are integers from 0 to M, so their difference is an integer of modulus ≤ M and is found exactly. In the carries |a_l| ≤ M + 2^15 < 2^53 before each step: true for l = 0; then a_l/2^38 is exact, |c| ≤ (M+2^15)/2^38 + 1/2 < 2^15, the new a_l is an integer of modulus ≤ 2^37, and a_(l+1) + c is an integer of modulus ≤ M + 2^15. So all is exact. Put N\* = Σ a_l·2^(38l) with the new digits. The carries do not change this sum, so N\* = (the old sum) − q·P.

*Step 2, partial sums.* Let X_l be the part of N\* from the digits l, …, L−1. The digits below l add up to at most 2^37·(2^(38l)−1)/(2^38−1) < 0.501·2^(38l). X_l is a multiple of 2^(38l). So X_l = 0, or |N\*| ≥ |X_l| − 0.501·2^(38l) ≥ 0.499·|X_l|. Hence |X_l| ≤ 2.01·|N\*| for all l.

*Step 3, the errors of the leading sum.* Let numbers x_1, …, x_n with n ≤ 8 be added to the triple. Let h_i be the leading number after x_i, with the error e_i, and E_i = |e_1| + … + |e_i|. Let X_i be the exact sum of the start value and x_1, …, x_i, and |X_i| ≤ A for all i. Then h_i = X_i − (e_1+…+e_i), so |e_i| ≤ u·|h_i| ≤ u·(A + E_i), that is A + E_i ≤ (A + E_(i−1))/(1−u). Hence
 (E) E_i ≤ ((1−u)^(−i) − 1)·A ≤ i·u·(1+2^(−49))·A.
Before the scaling all numbers are integers below 2^300, so all errors are finite. The start value a_(L−1)·2^(38(L−1)) is exact, and at most 6 numbers are added. With step 2, (E) gives |h − N\*| ≤ 6u·(1+2^(−49))·2.01·|N\*| ≤ 14u·|N\*|.

*Step 4, N\* = N.* Let the mark be 0. Then |h| ≤ bound ≤ 2^B·(1+2^(−40)); a bound that is NaN would give the mark 1. By step 3 |N\*| ≤ 2^B·(1+2^(−39)), so |N\* − N| ≤ 2^B·(2+2^(−39)). This is less than P/256, since P/256 ≥ 2^(B+1)·(1+2^(−20)) = 2^B·(2+2^(−19)). By step 1 N\* − N is a multiple of P, or of P/p₀ ≥ P/256 if the remainders of one modulus p₀ are wrong. So N\* = N. How good q is does not matter. *One wrong modulus:* here N\* = N means that the old sum is ≡ N modulo P. This was excluded, so the mark is 1.

*Step 5, finite numbers.* Let the mark be 0 and out_hi finite. Going back through the last four sums, h', g, then t₂, t₁, then m', and h, m, r before them are finite. Going back through the two additions of c_lo and c_hi: r is finite, so the r before it and the error added to it are finite; so the second sum has finite summands, among them the error of the first; so the first sum has finite summands. Hence c_lo, c_hi and the scaled h, m, r are finite. |t₁| ≤ u·|m'| and |g| ≤ 2u·(|m'|+|h'|) are below the largest double, so out_3 and out_lo are finite, and the last four sums are exact. The two scalings are exact: h, m, r are integers before them, so a product that is not 0 is at least 2^(−1022) in modulus, and it did not overflow, because ±∞ would stay ±∞.

*Step 6, all errors together.* As the scalings are exact, we may think of the scaled numbers from the start. The exact partial sums are X_l·sc1·sc2, then Z + c_hi, then Z + c_hi + c_lo; all are at most A in modulus, by steps 2 and 4. There are n ≤ 8 additions. Let f_i be the error of the second sum in addition i, F_i = |f_1| + … + |f_i|, and m_i, r_i the other two numbers.
- m_i = (e_1+…+e_i) − (f_1+…+f_i), so |f_i| ≤ u·|m_i| ≤ u·(E_i + F_i). By induction with (E), |f_i| ≤ i·u²·(1+2^(−47))·A and F_i ≤ (i(i+1)/2)·u²·(1+2^(−47))·A: indeed (1−u)·|f_i| ≤ u·(E_i + F_(i−1)) ≤ i·u²·A·(1+2^(−49)+4u).
- r_i is the rounded sum of r_(i−1) and f_i, so |r_i| ≤ (1+u)^i·F_i, and this rounding is at most u·(1+u)^7·F_i. The sum of i(i+1)/2 for i = 1, …, 8 is 120. So all these roundings together are at most 121·u³·A.

Hence h + m + r = Z + c_hi + c_lo up to 121·u³·A. As the last four sums are exact, out_hi + out_lo + out_3 = h + m + r. This is conclusion 1. Conclusion 3 is `sum_exact`.

*Step 7, the third word.* |m| ≤ E_8 + F_8 ≤ 8.01·u·A, |r| ≤ 37·u²·A, so |m'| ≤ 8.02·u·A. Also |t₁| ≤ u·|m'|, |t₂| ≤ u·|h'|, and |out_3| ≤ u·|g| ≤ u·(1+u)·(|t₁|+|t₂|).
- If |m'| ≤ |h'|/8: |g| ≤ (1+u)·(9/8)·u·|h'| ≤ 2u·|h'|, so |out_hi| ≥ (1−u)(1−2u)·|h'|, and |out_3| ≤ (9/8)(1+u)·u²·|h'| ≤ (6/5)·u²·|out_hi|.
- Otherwise |h'| < 64.16·u·A, and |out_3| ≤ u²·(1+u)·(8.02+64.16)·u·A < 73·u³·A.

With conclusion 1 the error of out_hi + out_lo is at most (6/5)·u²·|out_hi| + 194·u³·A, and 194·u³ < 2^8·u³ = 2^(−151). This is conclusion 2.

*Step 8, no overflow.* Let the mark be 0, |c_hi|, |c_lo| ≤ 2^1000 and |N·sc1|, |Z| ≤ 2^900. By (E) and step 6, |h|, |m|, |r| ≤ 2·|N| before the scaling. So all numbers after sc1 and after sc2 are at most 2^901, and in all later sums they stay below 2^1003. So every sum and every error is finite. ∎

The constants were computed again with fractions, and the steps were tried on 689,317 random examples (the largest error of conclusion 1 was 1.22·u³·A). This is a check, not a part of the proof.

**Used by.** `arith/kernels/residue_product.cu:427` (`crt_entries`); `elimination/kernels/factor.cu:304` (`reconstruct`).

**Open.** Nothing.

## `row_square_sum` (lines 224-237)

**Assumes.**
- Each inner exponent, if there are any, is at most 1022 in modulus. *Caller:* they are cut to −200 … 200 where they are made, `arith/front.py:194` and `elimination/factor.py:241`. *Test:* `arith/residue_product.py:390` reports bit 16 if one is above 500. Only the call at `arith/residue_product.py:392` hands over exponents. The other one, `arith/residue_product.py:358`, passes on those of its own callers (`arith/balls.py:814`, `cells/elimination.py:481`), and these give none.
- There is one inner exponent for each entry, that is, for each a >> shift. *Caller:* `arith/front.py:223, 229` and `elimination/factor.py:277, 285`: the exponents are made from the diagonal of the block whose columns are used.
- first < step, and n_vals + step ≤ 2^31, so that the 32-bit index does not wrap. *Caller:* lines 269 and 284 with step 32 and 256. For the length: a row handed to `to_integers` with more than 65535·512 entries makes the launch at line 500 fail, since CUDA allows at most 65535 blocks in the second direction (*specification*), and then `arith/residue_product.py:402` gives no result. So n_vals ≤ 67,107,840. The rows at `arith/balls.py:814` and `cells/elimination.py:481` have no more entries than a matrix that goes through `to_integers` next to them (`arith/balls.py:812`, `cells/elimination.py:482`).

Nothing is assumed about the numbers in the row.

**Concludes.** One output, the returned number sq. It is ≥ 0, +∞ or NaN. If it is finite, then all numbers read are finite, and sq ≥ Σ (|h_a|+|l_a|)²·4^(e_a) over the positions a = first, first+step, …. sq = 0 only if all numbers read are 0; otherwise sq ≥ 2^(−1074).
Rows with and without low part, with and without inner exponents are covered.

**Computes.** An upper bound for this sum. For each position z = RU(|h_a|+|l_a|), then z ← RU(z·2^(e_a)) if exponents are given, then sq ← RU(z²+sq), starting at 0.

**Why.** All numbers are ≥ 0 and every step rounds upwards, so no step goes below the exact value, and a positive value does not become 0. An infinite term or a NaN stays in the sum to the end, since the terms are not negative.

**Used by.** `arith/kernels/residue_product.cu:269` (`row_norms_by_warp`), `:284` (`row_norms_by_block`).

**Open.** Nothing.

## `store_row_norm` (lines 241-257)

**Assumes.**
- sq is ≥ 0, +∞ or NaN. *Caller:* lines 271-273 and 286-288: sums of the results of `row_square_sum`, by the contracts of `warp_sum_ru` and `block_sum_ru`.
- If an array for exponents is given, then 24 ≤ bits ≤ 124. *Test:* `arith/residue_product.py:373`. The call at `arith/residue_product.py:358` gives no such array.
- The root is rounded upwards correctly. *Specification: CUDA.*
- Only one thread calls it for row i. *Caller:* lines 272 and 287.

**Concludes.** Outputs: norm[i]; row_exp[i], if this array is given; bit 1 of the fault word that is handed over.
1. norm[i] is ≥ 0, +∞ or NaN. If it is finite, then sq is finite and norm[i]² ≥ sq. It is 0 only if sq = 0. Otherwise it is at least 2^(−537), so it is not subnormal.
2. Bit 1 is set unless norm[i] < 10^105. A NaN or +∞ sets it.
3. If norm[i] < 10^105, then row_exp[i] = s with norm[i]·2^s < 2^bits/(1+2^(−10)) and bits−349 ≤ s ≤ bits+340. So |s| ≤ 480. If norm[i] is not below 10^105, then s = bits.

Conclusion 1 does not need bit 1. This matters for the call at `arith/residue_product.py:358` with the range test switched off (`arith/balls.py:814`, `cells/elimination.py:481`). There bit 1 goes into a word that nobody reads (`arith/residue_product.py:357`). The caller must accept that the result can be +∞ or NaN and then bounds nothing.

**Computes.** norm[i] = RU(√sq). For 0 < norm[i] < 10^105: w = RU(norm[i]·(1+2^(−10))), t = the integer with 2^(t−1) ≤ w < 2^t, and s = bits − max(−340, t). For norm[i] = 0: s = bits.

**Why.** 1: RU(√sq)² ≥ sq, and sq > 0 means sq ≥ 2^(−1074). 3: norm[i]·(1+2^(−10)) ≤ w < 2^t ≤ 2^(bits−s). As 10^105·(1+2^(−10)) < 2^349, also w < 2^349 and t ≤ 349. This gives s ≥ bits−349 ≥ −325, and s ≤ bits+340 ≤ 464.

**Used by.** `arith/kernels/residue_product.cu:273` (`row_norms_by_warp`), `:288` (`row_norms_by_block`).

**Open.** Nothing.

## `row_norms_by_warp` (lines 260-274)

**Assumes.**
- It runs on at least n_rows/4 blocks of 128 threads. *Caller:* `rp_row_norms`, line 476.
- hi, and lo if given, hold n_rows rows of n_vals doubles, with the distance ld from row to row, and no conjugation or change of sign is left undone. *Test:* `arith/residue_product.py:338-345`, called at `:350` and `:370`.
- The inner exponents and the length of the row are as in `row_square_sum`. *Supplier: as given there.*

**Concludes.** Outputs: norm[i] and, if asked for, row_exp[i] for every row i < n_rows; bit 1 of the fault word. Nothing else is written.
For every row norm[i] is ≥ 0, +∞ or NaN. If it is finite, all numbers of the row are finite and norm[i] is at least the weighted norm of the row. Conclusions 1 to 3 of `store_row_norm` hold for it; norm[i] = 0 only if all numbers of the row are 0.

**Computes.** For each row an upper bound for its weighted norm. 32 threads share a row: thread t takes the positions t, t+32, …. The 32 sums are added upwards.

**Why.** Each position belongs to exactly one of the 32 threads. All 32 threads of a warp have the same row, so all of them or none take the early exit. Then use `row_square_sum`, `warp_sum_ru` (thread 0 gets at least the sum of all 32, and a finite result means finite summands) and `store_row_norm`.

**Used by.** `arith/kernels/residue_product.cu:476` (`rp_row_norms`), for n_vals ≤ 2048.

**Open.** Nothing.

## `row_norms_by_block` (lines 277-289)

**Assumes.** It runs on n_rows blocks of 256 threads. *Caller:* `rp_row_norms`, line 479. The rest as for `row_norms_by_warp`, with the same suppliers.

**Concludes.** The same outputs and the same conclusion as `row_norms_by_warp`.

**Computes.** The same bound. One block has one row; thread t takes the positions t, t+256, …. The 256 sums are added upwards by `block_sum_ru`.

**Why.** As for `row_norms_by_warp`, with `block_sum_ru`. The shared array of 32 places is large enough, because 256 threads are 8 warps.

**Used by.** `arith/kernels/residue_product.cu:479` (`rp_row_norms`), for n_vals > 2048.

**Open.** Nothing.

## `row_rests` (lines 292-313)

**Assumes.**
- partial[i, k] comes from `row_integers` for the same rows, the same exponents and the same number of parts. *Caller:* `arith/residue_product.py:399-407`.
- norm[i] comes from `rp_row_norms` for the same rows and the same inner exponents, before `quantise` changes the rows. *Caller:* `arith/residue_product.py:392-394, 406`; one stream, in this order.
- The inner exponents are at most 500 in modulus. *Caller and test* as in `row_integers`.
- row_exp has a number s_i for every row i < n_rows, the same that `row_integers` read. *Caller:* `arith/residue_product.py:402, 406` hand over the same array. Its length: as in `row_integers`.
- 24 ≤ bits ≤ 124. *Test:* `arith/residue_product.py:373`.

**Concludes.** Outputs, for each row i < n_rows: rest[i], int_norm[i]; and bit 4 of the fault word.
Bit 4 is set if |s_i| > 480, and also unless int_norm[i] ≤ 2^bits (a NaN sets it). If |s_i| > 480, the two numbers are not written and keep what was in the memory. If bit 4 is not set, then for each row, with N_a the integers of `row_integers`:
1. |s_i| ≤ 480, and rest[i] and int_norm[i] are finite and ≥ 0.
2. |h_a|·2^(s_i+e_a) ≤ 2^bits and |l_a|·2^(s_i+e_a) ≤ 2^bits for all positions. So the test here supplies, after the event, what `row_integers` needs.
3. Σ_a (x_a − N_a·2^(−s_i−e_a))²·4^(e_a) ≤ rest[i]². The same holds with (d_a + d'_a)²·4^(−s_i−e_a) in place of the first factor, d_a and d'_a as in `row_integers`.
4. Σ_a N_a² ≤ int_norm[i]² ≤ 4^bits.
5. If rest[i] = 0, then N_a = x_a·2^(s_i+e_a) for all a. If rest[i] ≠ 0, then rest[i] ≥ 2^(−980).

**Computes.** Upper bounds for the loss and for the norm of the integers.
- R = the sum of partial[i, k] over k, each step rounded upwards.
- ρ = RU(RU(√R) + 2^(−500)) if R > 0, ρ = 0 if R = 0, NaN if R is NaN.
- int_norm[i] = RU(RU(norm[i]·2^(s_i)) + ρ), rest[i] = RU(ρ·2^(−s_i)).

**Why.** partial[i, k] is ≥ 0 or NaN in all cases, so int_norm[i] ≥ norm[i]·2^(s_i) + ρ if it is a number. With the test this gives 1 and 2: each |h_a|·2^(e_a) and |l_a|·2^(e_a) is at most norm[i]. So `row_integers` had what it needs, and ρ² ≥ Σ (d_a + d'_a)² ≥ Σ (x_a·2^(s_i+e_a) − N_a)². This is 3 after division by 4^(s_i).
4: the norm of N is at most that of x_a·2^(s_i+e_a) plus ρ. 5: rest[i] = 0 means ρ = 0 and all partial[i, k] = 0; otherwise ρ ≥ 2^(−500).

**Used by.** `arith/kernels/residue_product.cu:488` (`rp_row_rests`), from `arith/residue_product.py:406`. rest enters the error bound (`arith/residue_product.py:536-545`) and the tests "nothing was lost" (`arith/front.py:147`, `elimination/factor.py:172`). int_norm enters line 422 and `elimination/factor.py:262, 290`.

**Open.** Nothing.

## `row_integers` (lines 330-380)

**Assumes.**
- row_exp has a number s_i for every row i < n_rows. *Caller:* `arith/residue_product.py:402`. The array is made with one place for each row (`arith/residue_product.py:387`), or the caller of `to_integers` gives it: `arith/front.py:161, 167, 202, 203, 232, 247` cut it from a list with one number for each row of the matrix (`arith/front.py:132`); `elimination/factor.py:170, 260, 289` cut it from a list of 65,536 numbers (`elimination/factor.py:148`). When `elimination/factor.py:170` is reached from `elimination/factor.py:938`, the list is long enough if the pass has at most 65,536 rows: in the trees of the blocks by a later test (`checks/clauses.py:906-913`), in the last system *taken for granted ([glue]: `Audit/Common/Assumptions.md`, section 8, N27 (f))*.
- |s_i| ≤ 480. *Test:* line 304, made afterwards by `row_rests` (bit 4).
- There is one inner exponent for each entry, at most 500 in modulus. *Caller:* as in `row_square_sum`; they are cut to −200 … 200. *Test:* `arith/residue_product.py:390` (bit 16), made before.
- |h_a|·2^(s_i+e_a) and |l_a|·2^(s_i+e_a) are at most 2^bits. *Test:* line 311, made afterwards by `row_rests` (bit 4), conclusion 2 there; it fails for NaN and infinity. bits ≤ 124: *test* `arith/residue_product.py:373`.
- For conclusion 2 also: |N_a| ≤ 2^bits, with N_a as under Concludes; the two bounds above give only 2^(bits+1). *Test:* line 311, made afterwards by `row_rests` (bit 4), conclusion 4 there.
- For conclusion 3 also: s_i ≥ bits−349. *Caller:* by `store_row_norm`, conclusion 3, or because given exponents equal bits (`arith/front.py:132`, `elimination/factor.py:148`).
- bits ≤ 32W − 2. *Caller:* `arith/residue_product.py:401` makes W = 2 for bits ≤ 62 and else W = (bits+2)/32 rounded up; lines 501-506 choose W from the plan.
- The plan is right and fits to real or complex. *Supplier: as in `emit_residues`.*
- The padded length is a multiple of 128 and not below the length. The kernel runs on a grid of n_rows/4 times (padded length)/512 blocks, both rounded up, of 128 threads. *Caller:* `arith/residue_product.py:381`; `rp_residues`, lines 500 and 449-451.
- The arrays have the sizes used here. *Caller:* `arith/residue_product.py:398-404`; *test* for hi and lo: `arith/residue_product.py:338-345, 370`. With `quantise`, hi and lo do not overlap. *Caller:* they are the two parts of one new pair at `arith/front.py:202, 231`, `elimination/factor.py:259, 288`, `cells/elimination.py:482`.

**Concludes.** Outputs: partial[i, k]; the bytes of the residues, unless they are switched off; the matrix hi, lo itself, if `quantise` is on. No bit is set here.
For position a put f_a = 2^(s_i+e_a), and N_a = the integer nearest to h_a·f_a plus the integer nearest to l_a·f_a. For each row that satisfies the assumptions:
1. partial[i, k] is finite and at least Σ (d_a + d'_a)² over the positions of the entries 512k to 512k+511. Here d_a and d'_a are the distances of h_a·f_a and of l_a·f_a from the integers nearest to them, so |x_a·f_a − N_a| ≤ d_a + d'_a. It is 0 only if all these distances are 0.
2. For each entry below the length the bytes are the residues, in the sense of `emit_residues`, of N_a (real), or of the complex integer N_(2k) + i·N_(2k+1) (complex). With `conj` it is N_(2k) − i·N_(2k+1). From the length to the padded length they are the residues of 0.
3. With `quantise`, h_a and l_a are replaced by the nearest integers named above, times 1/f_a, without error. So the new pair stands for exactly N_a/f_a. A second call with the same exponents finds the same N_a, partial = 0, and changes nothing. The stored matrix is not conjugated.

For a row that fails a test, partial[i, k] is still ≥ 0 or NaN; its other outputs hold anything, and with `quantise` its old content is lost. The calls with `quantise` (`arith/front.py:202, 231`, `elimination/factor.py:259, 288`, `cells/elimination.py:482`) give a matrix that the calling function has just made. So a caller that catches the failure has not lost a matrix of its own here.
Rows from n_rows up to the padded number of rows are not written. The product reads them, but nobody reads its result there, since `crt_entries` stops at the true number of rows.

**Computes.** The integers N_a, their words N_a + 2^(32W−1) (or −N_a + 2^(32W−1) for the imaginary parts with `conj`), the residues, and partial[i, k] = the sum of RU(|rest_h| + |rest_l|)², all steps rounded upwards, where the rests are those of `nearest_int128`.

**Why.** Each entry of each row is taken by exactly one thread (`rp_residues`). |f_a| lies between 2^(−980) and 2^980, so `nearest_int128` applies: d_a ≤ |rest_h|, d'_a ≤ |rest_l|, and a rest 0 means distance 0. The sums go upwards (`warp_sum_ru`); the loop exit at line 340 is the same for a whole warp.
|N_a| ≤ 2^bits ≤ 2^(32W−2) by conclusion 4 of `row_rests`. So ±N_a + 2^(32W−1) lies strictly between 0 and 2^(32W), and its W words represent it.
3: an integer y ≠ 0 found here satisfies 1 ≤ |y| ≤ 2^bits. So |y|/f_a is at least 2^(−980). It is at most 2^(bits−s_i+500) ≤ 2^849, since s_i ≥ bits−349: by `store_row_norm`, or because given exponents equal bits (`arith/front.py:132`, `elimination/factor.py:148`). In this range the product with a power of two is exact.

**Used by.** `arith/kernels/residue_product.cu:449, 451` (`launch_row_integers`), from `rp_residues` and `arith/residue_product.py:402`.

**Open.** Nothing.

## `crt_entries` (lines 399-439)

**Assumes.** The two factors have the integer rows N_i (row i) and N'_j (column j). In N'_j a conjugation is already made, and in `elimination/factor.py` also the change of sign of some columns (`elimination/factor.py:155-163`); neither changes the norm of N'_j. G_ij = Σ_k N_ik·N'_jk is an integer, or a complex integer.
- For each requested entry the bytes in `res` are the remainders of G_ij, in the sense of `accumulate_digits`. *Caller:* `arith/residue_product.py:459`, from `modular_tile` (`arith/residue_product.py:416-440`), by its section and step 1 under `crt_tile` on the same page. The four calls of `crt_tile` (`arith/residue_product.py:494`, `arith/front.py:183`, `elimination/factor.py:232, 1326`) come directly after `modular_tile` with the same factors, the same tile and the same diagonal.
- int_norm_a[i] is at least the 2-norm of N_i and at most 2^(b_a); int_norm_b[j] is the same for N'_j with 2^(b_b). *Test:* line 311 with the conclusions of `row_rests`; otherwise bit 4 is set.
- b_a + b_b ≤ B. *Test:* `arith/residue_product.py:420`, in `modular_tile` for the same factors. b_a, b_b ≥ 24: *test* `arith/residue_product.py:373`.
- The row and column exponents s_i, t_j are at most 480 in modulus. *Test:* line 304; otherwise bit 4 is set.
- For "o_hi is finite" also: s_i ≥ b_a−349 and t_j ≥ b_b−349. *Caller:* by `store_row_norm`, conclusion 3, or because given exponents equal the number of bits (`arith/front.py:132`, `elimination/factor.py:148`).
- α = ±2^g with −21 ≤ g ≤ 19. *Test:* `arith/residue_product.py:447-448`.
- The plan is right. *Supplier: as in `accumulate_digits` and `crt_finish`.*
- The kernel runs with 128 threads in a block and enough blocks. *Caller:* `rp_crt`, lines 519-521 and 459-461.
- The arrays of C and of the result have the shape of the tile. They are the same array or do not overlap. *Test* of the shapes: `arith/residue_product.py:449-457`. *Caller* for the overlap: C and the result are the same tile at `arith/front.py:182-184`, `elimination/factor.py:230-233, 1325-1326`; otherwise the result is a new array.

Nothing is assumed about the size of the numbers in C.

**Concludes.** Outputs: o_hi, and o_lo and o_3 if they are given, at the requested places; bit 2 of the fault word.
An entry (i, j) of the tile is *requested* if i < n_rows and j < n_cols, and, when `lower` is on, j + col_off ≤ i + row_off. Every requested entry is written once. All others keep their old content.
If no bit is set: let Z = α·2^(−s_i−t_j)·G_ij and c = c_hi + c_lo (0 if not given), each for one part (real or imaginary), and A = 2.01·|Z| + |c_hi| + |c_lo|. If the number written into o_hi is finite, then c_hi, c_lo, o_lo and the third word are finite, and
1. |o_hi + o_lo − (c + Z)| ≤ (6/5)·u²·|o_hi| + 2^(−151)·A, |o_lo| ≤ u·|o_hi|, and o_hi = RN(o_hi + o_lo);
2. if only o_hi is kept, |o_hi − (c + Z)| ≤ u·|o_hi| + (6/5)·u²·|o_hi| + 2^(−151)·A;
3. with the third word the error is at most 121·u³·A.

o_hi is finite whenever c_hi and c_lo are at most 2^1000 in modulus and the lower bounds on the exponents hold. An entry that is not finite is not reported here.
c is read before the result is written, so the result may overwrite C.
Options: with and without C, c_lo, o_lo and `lower` are covered. o_3 is never asked for: the calls listed above pass none, or at most two result arrays. col_off is always 0 (`arith/residue_product.py:463`).

**Computes.** c + α·2^(−s_i−t_j)·G_ij for four entries (real) or two (complex) at a time: `accumulate_digits`, then `crt_finish` for each requested entry and part, with sc1 = α·2^(−s_i), sc2 = 2^(−t_j) and bound = RU(RU(int_norm_a[i]·int_norm_b[j])·(1+2^(−40))).

**Why.** By the inequality of Cauchy and Schwarz each part of G_ij is at most int_norm_a[i]·int_norm_b[j] ≤ 2^(b_a+b_b) ≤ 2^B in modulus. Rounding upwards keeps order and 2^(b_a+b_b)·(1+2^(−40)) is a double, so bound ≤ 2^B·(1+2^(−40)). The scales are at least 2^(−21−480−480) = 2^(−981). So `crt_finish` applies.
Finite: the exponents satisfy s_i ≥ b_a−349 and t_j ≥ b_b−349, by `store_row_norm`, or because given exponents equal the number of bits (`arith/front.py:132`, `elimination/factor.py:148`). So |Z| ≤ 2^(19+698) and |G_ij·α·2^(−s_i)| ≤ 2^(19+349+124).

**Used by.** `arith/kernels/residue_product.cu:459, 461` (`launch_reconstruct`), from `rp_crt` and `arith/residue_product.py:459`. The error bound of the product (`arith/residue_product.py:536-545`) allows 2^(−145)·|α| times the product of the norms for the part with |Z|. The parts with |o_hi| and |C| are paid by the callers: the ball kernels (`arith/kernels/balls.cuh:217-222`), and `arith/front.py:384, 447`; for the eliminations of `elimination/factor.py` the terms stand at `:1138` and `:1275` there.

**Open.** Nothing.

## `rp_row_norms` (lines 471-482)

**Assumes.** As `row_norms_by_warp`, with the same suppliers. n_rows ≥ 1; for n_rows = 0 the launch is refused and the caller gets no result. *Specification: CUDA.*

**Concludes.** Outputs: the returned number; norm, row_exp (if given) and bit 1, written later on the card. If the returned number is 0, the kernel is launched on the stream handed over, and every row i < n_rows gets the conclusion of `row_norms_by_warp`, once. If it is not 0, there is no result: *test* `arith/residue_product.py:281-282`, called at `:358` and `:392`. An older error that was still waiting also gives a number that is not 0 (`Audit/Common/Assumptions.md`, section 8, N2); then a good result is refused, which is harmless. This holds for all four functions `rp_...` that start a kernel.

**Computes.** The bounds for the weighted norms of all rows. Rows of at most 2048 positions go to `row_norms_by_warp` with n_rows/4 blocks, rounded up, of 128 threads. Longer rows go to `row_norms_by_block` with one block of 256 threads for each row.

**Why.** With 4 warps in a block, row i belongs to warp i mod 4 of block ⌊i/4⌋ and to no other. In the second case it belongs to block i.

**Used by.** `arith/residue_product.py:358` (`row_norms`), `:392` (`to_integers`).

**Open.** Nothing.

## `rp_row_rests` (lines 484-491)

Exact: it launches `row_rests` with n_rows/128 blocks, rounded up, of 128 threads. Thread t of block β has row 128β + t, so every row i < n_rows is treated once and no other row is touched. It returns 0 if the launch was accepted; otherwise there is no result (*test* `arith/residue_product.py:281-282, 406`). It assumes n_rows ≥ 1 and arrays of the right length; *caller* `arith/residue_product.py:384-385, 400, 406`. The caller uses that every row gets the conclusion of `row_rests`, and that the kernel runs after `row_integers`, since both are on the same stream (`arith/residue_product.py:402-407`; *specification*: the kernels of one stream run in order).

## `rp_residues` (lines 493-508)

Exact: it launches `row_integers` with the number W of words of the plan and the form for real or complex numbers. The grid has n_rows/4 times (padded length)/512 blocks, both rounded up, of 128 threads. In block (β, γ) the thread with warp w and place q in the warp treats row 4β + w and, for g = 0, 1, 2, 3, the four entries from 4·(q + 32·(4γ + g)) on. This start is a multiple of 4, and every multiple of 4 below the padded length occurs exactly once for each row. So every pair (row, entry) is treated once, and partial has one number for each row and each γ. W = 2 and 3 are chosen by name and everything else becomes W = 4; this is right because the plan is made only for 2, 3 or 4 words (*caller* `arith/residue_product.py:401, 405`). The padded length is a multiple of 128 (*caller* `arith/residue_product.py:381`). A padded length above 65535·512 is refused by CUDA; then the returned number is not 0 and there is no result (*test* `arith/residue_product.py:281-282, 402`). The only caller is `arith/residue_product.py:402`.

## `rp_crt` (lines 510-532)

Exact: it launches `crt_entries` with the number L of digits of the plan (2 to 7) and the form for real or complex numbers. For another L it returns 3 and nothing runs. With v = 4 entries in a group (real) or 2 (complex) and n = n_cols/v, rounded up, there are n_rows·n threads that work. Thread number t treats row ⌊t/n⌋ and the group of columns from v·(t mod n) on. So every entry of the tile belongs to exactly one thread. The threads above n_rows·n, which fill the last block, stop because their row number is not below n_rows. It assumes n_rows, n_cols ≥ 1 (*caller* `arith/residue_product.py:459`; the loops at `arith/residue_product.py:483-487`, `arith/front.py:175-178`, `elimination/factor.py:224-227, 1318-1322` give no empty tile), and that a last group which reaches beyond n_cols still lies in the buffer, whose row length is a multiple of 256 (*test* `arith/residue_product.py:426, 429`). A returned number that is not 0 means that there is no result (*test* `arith/residue_product.py:281-282, 459`). The only caller is `arith/residue_product.py:459`.

## Other functions

| function, lines | class | what it is |
|---|---|---|
| `centred_mod` 63-66 | part of `emit_residues` | X mod p − ⌊p/2⌋ by one multiplication; needs X < 2^21 |
| `pack_bytes` 69-72 | part of `emit_residues` | the lowest bytes of four numbers in one word, the first in the lowest place |
| `dot_bytes` 76-81 | part of `emit_residues` | the sum of products of the bytes of two lists of W words, added to a given number |
| `u32_to_double` 129-132 | part of `accumulate_digits` | a 32-bit integer as a double, exact |
| `push_triple` 135-141 | part of `crt_finish` | adds one number to the running triple (h, m, r) |
| `launch_row_integers` 445-452 | glue, in `rp_residues` | chooses the form for real or complex numbers |
| `launch_reconstruct` 455-462 | glue, in `rp_crt` | the same for `crt_entries` |
| `rp_plan_bytes` 466-469 | glue | the size of the plan in bytes; `arith/residue_product.py:115-116` compares it with the size on the Python side |

The test of the size does not compare the order of the fields. They were compared by reading: lines 18-31 and `arith/residue_product.py:85-106` have the same 19 fields, in the same order and with the same types. The abbreviation at lines 33-42 returns 1 if CUDA refused the launch, and 0 otherwise. No function of this file is without a caller.
