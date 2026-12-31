# arith/kernels/exact_arith.cuh

The smallest building blocks of the programs on the card: the seven rounded operations, the exact power of two, the sum and the product of two numbers together with their rounding error, and sums over many threads that are never too small.
All other kernel files use them, except `arith/kernels/fma_product.cu`, which calls the operations of the card directly.
Pairs h + l of two doubles rest on `sum_exact`. The row norms of the integer product (`arith/kernels/residue_product.cu`) and the row sums of `abs_sums_kernel` (`arith/kernels/front_kernels.cuh`) rest on `warp_sum_ru`. The column sums of `abs_sums_kernel` do not; they use only `fma_ru` and `add_ru`.

## Numbers and rounding (used by all sections)

**Numbers.** u = 2^(−53), η = 2^(−1074), Ω = 2^1024 − 2^971.
- G is the set of all M·2^e with integers M, e, |M| ≤ 2^53 − 1, e ≥ −1074. There is no upper limit for e.
- The *finite* doubles are the elements of G of modulus at most Ω. A double is finite, +∞, −∞ or "not a number" (NaN).
- The sign of a zero is not recorded here. A function that divides by a stored number, or reads its bits, must look at it on its own page.

**Rounding.** For real x, RN(x) is the element of G nearest to x; in a tie it is the one that can be written with an even M (or 0). RU(x) is the smallest element of G that is ≥ x.

**Facts.** x and y are real.

- **(R1)** *If x is an integer multiple of 2^k with k ≥ −1074 and |x| ≤ 2^(k+53), then x ∈ G.* Write x = M·2^k. If |M| < 2^53 this is the definition. If |M| = 2^53, then x = ±2^52·2^(k+1).
- **(R2)** *|RN(x) − x| ≤ |f − x| for all f ∈ G; RN(f) = f for f ∈ G; RN(−x) = −RN(x); x < y implies RN(x) ≤ RN(y).* Only the last needs a word. Suppose p = RN(y) < q = RN(x). As q is at least as near to x as p, x ≥ (p+q)/2. As p is at least as near to y as q, y ≤ (p+q)/2. This contradicts x < y.
- **(R3)** *Let t ≥ −1074 and 2^(t+52) ≤ |x| < 2^(t+53). Then RN(x) is a multiple of 2^t, |RN(x)| ≥ 2^(t+52) and |RN(x) − x| ≤ 2^(t−1).* By (R2) and 2^(t+52) ∈ G we get |RN(x)| ≥ 2^(t+52). An element M·2^e of G of at least this size has 2^e > 2^(t−1), as |M| < 2^53; so it is a multiple of 2^t. All multiples of 2^t of modulus ≤ 2^(t+53) are in G by (R1), and one of them is within 2^(t−1) of x.
- **(R4)** *If |x| < 2^(−1022), then |RN(x) − x| ≤ η/2. If |x| ≤ η/2, then RN(x) = 0.* All multiples of η of modulus ≤ 2^(−1021) are in G by (R1), and all elements of G are multiples of η. At |x| = η/2 the tie goes to 0, which is even; ±η is odd.
- **(R5)** *If the result of a rounded +, −, × or fused multiply-add is finite, all its arguments are finite and the result is the rounded exact value.* By IEEE 754 an infinite argument gives an infinite result or NaN (for ∞ − ∞ and 0·∞), and a NaN gives NaN.
- **(R6)** Let P be the set of doubles that are finite and ≥ 0, or +∞, or NaN; that is, not negative and not −∞. *If x, y ∈ P, the sum x + y rounded upwards is in P. If it is finite, then x and y are finite and it is ≥ x + y.* For finite x, y the exact sum is ≥ 0, so the result is RU(x+y) ≥ x + y ≥ 0, or +∞. If one is +∞ and none is NaN, it is +∞. If one is NaN, it is NaN. The second claim is (R5). The same holds, with the same proof, for a product and a fused multiply-add of numbers in P; there 0·∞ = NaN is also in P.

## `add_rn` (line 18)

**Assumes.** Nothing. *Specification: IEEE 754 and the CUDA document for the operation; very small results are kept (gradual underflow). The compiler must not merge or reorder operations: flag at `arith/build.py:23`, and the rounding is part of the name of each operation.* The program's own test, `arith/float_checks.py:41-64, 167-178`, tries five sums, differences and products on the card. It is a sample, not a supplier, and it does not try a fused operation or rounding upwards.

**Concludes.** One output. For finite x, y it is RN(x+y) if |RN(x+y)| ≤ Ω, otherwise the infinity with the sign of x+y. For other arguments it follows IEEE 754: NaN if one argument is NaN, ∞ − ∞ is NaN, any other sum with an infinite term is this infinity.

**Computes.** x + y, rounded to nearest. **Why.** This is the specification.

**Used by.** `sum_exact` 35, 38, `sum_exact_ordered` 46; `arith/kernels/balls.cuh` 18, 38; `arith/kernels/short_products.cuh` 58; `arith/kernels/residue_product.cu` 140, 200; `arith/kernels/front_kernels.cuh` 82, 92, 114, 223, 335, 574, 576; `elimination/kernels/factor.cu` 75, 77; `cells/kernels/sampled_bound.cu` 15, 17, 31, 32, 37, 40.

**Open.** Nothing.

## `sub_rn` (line 19)

**Assumes.** Nothing. *Specification, as for `add_rn`.*

**Concludes.** One output: the value that `add_rn` gives for x and −y.

**Computes.** x − y, rounded to nearest. **Why.** This is the specification.

**Used by.** `sum_exact` 36, 37, 38, `sum_exact_ordered` 47; `arith/kernels/short_products.cuh` 56, 243, 245; `arith/kernels/residue_product.cu` 53, 131; `arith/kernels/front_kernels.cuh` 82, 102, 213; `cells/kernels/sampled_bound.cu` 29, 31, 37.

**Open.** Nothing.

## `mul_rn` (line 20)

**Assumes.** Nothing. *Specification, as for `add_rn`.*

**Concludes.** One output. For finite x, y it is RN(xy) if |RN(xy)| ≤ Ω, otherwise the infinity with the sign of xy. NaN if one argument is NaN, and for 0·∞. Any other product with an infinite factor is the infinity with the right sign.

**Computes.** x·y, rounded to nearest. **Why.** This is the specification.

**Used by.** `prod_exact` 55; `arith/kernels/balls.cuh` 25, 171, 173, 180, 189, 191, 208; `arith/kernels/short_products.cuh` 172; `arith/kernels/residue_product.cu` 51, 57, 191, 198, 202, 205, 207-209, 358, 361, 414; `arith/kernels/front_kernels.cuh` 103, 334, 335, 533, 569, 570, 620, 621, 627, 628, 683, 724; `elimination/kernels/factor.cu` 67, 118, 217, 218, 293, 356, 456; `cells/kernels/sampled_bound.cu` 15, 28, 31-36.

**Open.** Nothing.

## `fma_rn` (line 21)

**Assumes.** Nothing. *Specification, as for `add_rn`.*

**Concludes.** One output. For finite x, y, z it is RN(xy + z), with one rounding for the whole expression, if this has modulus ≤ Ω; otherwise the infinity with the sign of xy + z. NaN if an argument is NaN, for 0·∞, and if xy and z are infinite with opposite signs. In all other cases with an infinite argument it is infinite.

**Computes.** x·y + z, rounded once to nearest. **Why.** This is the specification.

**Used by.** `prod_exact` 56; `arith/kernels/balls.cuh` 26-28; `arith/kernels/short_products.cuh` 55, 58; `arith/kernels/residue_product.cu` 58, 156, 174, 175, 192, 195, 199; `arith/kernels/front_kernels.cuh` 63, 103; `cells/kernels/sampled_bound.cu` 40, 41, 99, 100, 121.

**Open.** Nothing.

## `add_ru` (line 22)

**Assumes.** Nothing. *Specification, as for `add_rn`.*

**Concludes.** One output. For finite x, y it is RU(x+y) if −Ω ≤ x+y ≤ Ω, +∞ if x+y > Ω, and −Ω if x+y < −Ω. So it is never below x+y. Arguments that are not finite are treated as in `add_rn`. For x, y ∈ P fact (R6) holds.

**Computes.** x + y, rounded upwards. **Why.** This is the specification.

**Used by.** `warp_sum_ru` 66; `arith/kernels/balls.cuh` 45, 51, 52, 90, 99, 108, 122, 306, 348, 375; `arith/kernels/short_products.cuh` 27, 91, 147; `arith/kernels/residue_product.cu` 231, 300, 302, 308, 362; `arith/kernels/front_kernels.cuh` 460, 462, 464, 480, 495; `elimination/kernels/factor.cu` 222, 361.

**Open.** Nothing.

## `mul_ru` (line 23)

**Assumes.** Nothing. *Specification, as for `add_rn`.*

**Concludes.** One output. For finite x, y it is RU(xy) if −Ω ≤ xy ≤ Ω, +∞ if xy > Ω, and −Ω if xy < −Ω. Arguments that are not finite are treated as in `mul_rn`. For x, y ∈ P fact (R6) holds.

**Computes.** x·y, rounded upwards. **Why.** This is the specification.

**Used by.** `arith/kernels/balls.cuh` 210; `arith/kernels/short_products.cuh` 81; `arith/kernels/residue_product.cu` 233, 251, 308, 310, 422; `arith/kernels/front_kernels.cuh` 469; `elimination/kernels/factor.cu` 294, 359.

**Open.** Nothing.

## `fma_ru` (line 24)

**Assumes.** Nothing. *Specification, as for `add_rn`.*

**Concludes.** One output. For finite x, y, z it is RU(xy + z), with one rounding, if −Ω ≤ xy + z ≤ Ω, +∞ above Ω, and −Ω below −Ω. Arguments that are not finite are treated as in `fma_rn`. For x, y, z ∈ P fact (R6) holds.

**Computes.** x·y + z, rounded once upwards. **Why.** This is the specification.

**Used by.** `arith/kernels/balls.cuh` 48, 90, 99, 108, 122, 182, 193, 220, 313, 314, 319, 360, 362, 375; `arith/kernels/short_products.cuh` 91, 157, 158; `arith/kernels/residue_product.cu` 234, 363; `arith/kernels/front_kernels.cuh` 468.

**Open.** Nothing.

## `pow2i` (line 27)

Exact: for an integer e with −1022 ≤ e ≤ 1023 the result is exactly 2^e. The function puts e + 1023 into the eleven exponent bits of a double and sets all other bits to 0; by the format of IEEE 754 this is the number 2^e (`Common/Assumptions.md`, section 8, N28). Outside this range the result is not 2^e: it is 0 for e = −1023, +∞ for e = 1024, −∞ for e = −1024, and beyond that a number without meaning, possibly negative or infinite. The function does not test e. So the range of e is an assumption, and every call must supply it:

| call | exponent | why it is in the range |
|---|---|---|
| `arith/kernels/residue_product.cu:202, 205` | 38(L−1), 38l with 0 ≤ l < L | L ≤ 7, *test* `arith/residue_product.py:143`; so at most 228 |
| `residue_product.cu:233` | ± inner exponent | modulus ≤ 200, see (a) |
| `residue_product.cu:308, 310` | ± row exponent s | modulus ≤ 480, *test* `residue_product.cu:304`: otherwise the kernel returns before this line |
| `residue_product.cu:311` | the bit count of the row integers | from 24 to 124, *test* `arith/residue_product.py:373` |
| `residue_product.cu:349, 350` | ±(s ± inner exponent) | modulus ≤ 664, see (a) and (b) |
| `residue_product.cu:414, 421` | − row exponent, − column exponent | modulus ≤ 464, see (b) |
| `arith/kernels/front_kernels.cuh:563, 564` | - | never reached: `extend_add` in `arith/front.py:79` has no caller |
| `front_kernels.cuh:614, 615` | ±E | modulus ≤ 900, *test* `front_kernels.cuh:610`: otherwise the kernel returns before |
| `elimination/kernels/factor.cu:67` | 43 | constant |
| `factor.cu:118` | shift and bit count | *caller* `elimination/stored_forms.py:516-518` and `elimination/factor.py:1093-1094`: 92 and 94; `factor.py:405` (from `:844, 958`): both equal to `bits` = 90, see (c) |
| `factor.cu:206` | e | −700 to 600, *test* `factor.cu:202`, which otherwise reports a fault and puts e = 0 |
| `factor.cu:293, 294` | −b, 2b | b = `bits` = 90, see (c); calls `factor.py:814, 943, 1064` |
| `factor.cu:346` | e | −600 to 600, *test* `factor.cu:342`, otherwise fault and e = 0 |
| `factor.cu:446` | t, and a bit count | t from −900 to 900, *test* `factor.cu:442`, otherwise fault and t = 0; the bit count is 94, `stored_forms.py:849` |

(a) *Inner exponents.* They are given only at `arith/front.py:223, 229` and `elimination/factor.py:277, 285`. There they are clamped to −200 … 200 when they are made (`front.py:194`, `factor.py:241`). The other user of `residue_product.cu:233`, `row_norms`, is never called with inner exponents. There is also a test for modulus ≤ 500 with a report in the fault word (`arith/residue_product.py:390`); the range here does not depend on it.

(b) *Row exponents.* Let b be the bit count, 24 ≤ b ≤ 124. Either they are given by the caller, and then all are equal to b (`front.py:132`, `factor.py:148`). Or `store_row_norm` makes them (`residue_product.cu:248-255`): s = b, or s = b − max(−340, m), where m is the integer with 2^(m−1) ≤ w < 2^m, for w = the row norm times 1 + 2^(−10), rounded upwards. (If w < 2^(−1022), the code finds −1022 instead of m. Both are below −340, so the maximum is the same.) The second happens only if the norm is below 10^105 < 2^348.9; then w < 2^349 and m ≤ 349. So −325 ≤ s ≤ 464 in all cases, also if the norm is infinite or NaN.
The array at `factor.py:148` has 65,536 places. That no call has more rows is the duty of the page of `elimination/factor.py`; with more rows a kernel would read past the array.

(c) *The bit count of a packed front.* The only place that makes a `PackedFront` is `elimination/factor.py:636`, and its only caller, `elimination/numeric.py:313-314`, hands over the constant 90 (`numeric.py:28`). The test at `factor.py:670` gives only the upper limit 92. A lower limit is needed too: a very negative bit count would leave the range. The constant supplies both.

**Used by.** The calls in the table. They rely on nothing else.

**Open.** Nothing.

## `plus_infinity` (line 29)

Exact: the double +∞, made from its bits (`Common/Assumptions.md`, section 8, N28). The two callers put it into a radius, where it means that the ball claims nothing: `ball_inv` (`arith/kernels/balls.cuh:210`) and `entry_radius` (`arith/kernels/short_products.cuh:90`).

## `sum_exact` (lines 33-41)

**Assumes.** Nothing about a and b; they may be infinite or NaN. The variables that receive s and e must be two different variables. *Caller: true in every call listed below.* They may be the variables that held a and b, because a and b are passed by value.

**Concludes.** Outputs: s and e. Nothing else is changed. s is always the result of `add_rn` for a and b. So if s is finite, then a and b are finite and s = RN(a+b), by (R5).
1. If e is finite, then a, b and s are finite, s = RN(a+b), **s + e = a + b exactly**, and |e| ≤ u|s|.
2. If a, b or s is not finite, then e is NaN. (The callers need only: e is not finite.)
3. If a, b and s are finite and |b| < Ω, then e is finite.

The condition |b| < Ω in 3 is needed. For b = Ω and a = −3·2^970 one gets s = Ω − 2^971, but e = NaN. This does no harm: by 1, a finite e is always right.

**Computes.** The rounded sum and its exact error. The error is found by undoing the addition:
- s = RN(a+b)
- q = RN(s−a), the part of s that comes from b; r = RN(s−q), the part that comes from a
- e = RN(RN(a−r) + RN(b−q))

**Why.** *Part A: the course without upper limit.* Let a, b ∈ G, and let s, q, r, e be the numbers given by the formulas above with RN: ℝ → G. Put d = a + b − s. We show

> (i) d ∈ G, |d| ≤ min(|a|, |b|), |d| ≤ u|s|.
> (ii) If |a| ≥ |b| or a = 0, then s − a ∈ G.
> (iii) Let g = q − (s−a) be the error of q. Then g, a−g and d−g are in G, and |g| ≤ |d|. If g ≠ 0, then |a| < |b|. Hence r = a−g, a−r = g, b−q = d−g, and e = RN(g + (d−g)) = d.

So s + e = a + b.

*Step 1.* If a + b ∈ G (this includes a = 0 and b = 0), then s = a+b, d = 0, s−a = b ∈ G, q = b, g = 0, and all claims hold. From now on a + b ∉ G; so a ≠ 0 and b ≠ 0.

*Step 2, notation.* For x ∈ G, x ≠ 0, let E(x) = max(−1074, j), where 2^(j+52) ≤ |x| < 2^(j+53). By the proofs of (R3) and (R4) x is a multiple of 2^E(x). So |x| ≤ (2^53 − 1)·2^E(x). If |x| ≤ |y|, then E(x) ≤ E(y). Let k = min(E(a), E(b)) and K = max(E(a), E(b)).

*Step 3, proof of (i).* a + b is a multiple of 2^k and not in G, so |a+b| > 2^(k+53) by (R1). Let t be the integer with 2^(t+52) ≤ |a+b| < 2^(t+53). Then t ≥ k+1. By (R3) s is a multiple of 2^t, |s| ≥ 2^(t+52) and |d| ≤ 2^(t−1) = u·2^(t+52) ≤ u|s|. By (R2) with f = b and with f = a, |d| ≤ |a| and |d| ≤ |b|. The one of a, b that has E = k is smaller than 2^(k+53). So d is a multiple of 2^k of modulus < 2^(k+53), and d ∈ G by (R1).
Also |a+b| < 2·2^(K+53), hence t ≤ K+1.

*Step 4, proof of (ii).* Let |a| ≥ |b|. Then E(a) = K and E(b) = k. We have s − a = b − d.
If t ≤ K: s and a are multiples of 2^t, and |b| < 2^(k+53) ≤ 2^(t+52). So |b−d| ≤ 2^(t+52) + 2^(t−1) ≤ 2^(t+53), and (R1) applies.
If t = K+1: s − a is a multiple of 2^K, |b| ≤ |a| ≤ (2^53 − 1)·2^K and |d| ≤ 2^(t−1) = 2^K. So |b−d| ≤ 2^(K+53), and (R1) applies.

*Step 5, proof of (iii) if s − a ∈ G.* Then q = s−a and g = 0. The three numbers are 0, a and d, all in G.

*Step 6, proof of (iii) if s − a ∉ G.* By step 4, |a| < |b|, so E(a) = k and E(b) = K. s − a = b − d is a multiple of 2^k and not in G. Let w be the integer with 2^(w+52) ≤ |s−a| < 2^(w+53). As in step 3, w ≥ k+1, and q is a multiple of 2^w. By (R2) with f = b, |g| ≤ |b − (b−d)| = |d|.
- g is a multiple of 2^k and |g| ≤ |d| < 2^(k+53). So g ∈ G.
- a − g = s − q is a multiple of 2^min(t,w), and min(t,w) ≥ k+1. Also |a−g| ≤ |a| + |d| ≤ 2|a| < 2^(k+54) ≤ 2^(min(t,w)+53). So a−g ∈ G.
- d − g = b − q is a multiple of 2^min(K,w), and |d−g| ≤ 2|d| ≤ 2^t. We need t ≤ min(K,w) + 53. For K this is step 3. For w: |a+b| < 2|b| gives |b| > 2^(t+51), so |s−a| ≥ |b| − |d| ≥ 2^(t+51) − 2^(t−1) ≥ 2^(t+50). Hence w + 53 > t + 50. So d−g ∈ G.

The rest of (iii) follows, because RN does not change elements of G. ∎

*Part B: finite numbers.* Let a, b and s be finite. Then s = RN(a+b), and Part A describes the course as long as no result exceeds Ω. If d ≠ 0, then 2^(t+52) ≤ |s| ≤ Ω < 2^1024, so t ≤ 971 and |d| ≤ 2^970. This also holds if d = 0. We go through the results:
- g and d−g have modulus ≤ 2·2^970 = 2^971; they are finite. The last result, d, is finite.
- r = a−g. If g = 0 this is a. If g ≠ 0, then |a| < |b| ≤ Ω. The finite double next below Ω is Ω − 2^971, so |a| ≤ Ω − 2^971 and |r| < Ω.
- q = RN(b−d). If |b| < Ω, then |b| ≤ Ω − 2^971, so |b−d| < Ω and |q| ≤ Ω.

So only q can leave the range, and only if |b| = Ω. This proves conclusion 3. If q leaves the range, the card holds q = ±∞. Then r = ∓∞, a−r = ±∞, b−q = ∓∞, and e = NaN. So if e is finite, all results are finite, Part A applies, and e = d. This is conclusion 1, given conclusion 2.

*Part C: conclusion 2.* If a or b is NaN, then s, q and b−q are NaN, so e is NaN. If a = ±∞, then s is a or NaN, and q = s−a is NaN, so e is NaN. If a is finite and b = ±∞, then s = b, q = b, and b−q is NaN. If a and b are finite and s = ±∞, then q = s, and r = s−q is NaN. In each case e is NaN. ∎

**Used by.**
- Pairs and balls: `arith/kernels/balls.cuh` 17, 19 (`pair_sum`), 37 (`pair_fma_unnormalised`), 323, 324, 329 (`band_kernel`), 379, 380, 385 (`short_product_store`); `arith/kernels/short_products.cuh` 243, 245 (`tile_product`).
- Products through integers: `arith/kernels/residue_product.cu` 138, 139 (`push_triple`), 213-216 (`crt_finish`).
- Elimination: `arith/kernels/front_kernels.cuh` 535, 537 (`diag_add_kernel`); `elimination/kernels/factor.cu` 67 (`words_to_pair`), 73, 74, 76, 78 (`extend_add`).
- Only in proposals for a factor, or in the additional test with a random vector: `front_kernels.cuh` 81, 91, 113, 115, 155, 222, 334, 336. No bound uses these results.
- Never reached: `front_kernels.cuh` 572, 573, 575, 577; the only way there is `extend_add` in `arith/front.py:79`, which has no caller.

**Open.** Nothing.

## `sum_exact_ordered` (lines 44-50)

**Assumes.**
- If a and b are both finite, then |b| ≤ |a| or a = 0. *Caller:*
  - `arith/kernels/balls.cuh:130, 140, 142` (`ball_mul`): a and b are the product and the error term from `pair_prod`. The page `balls.md` concludes it (`pair_prod`, conclusion 5): if the error term is finite, it is not larger than the product, or both are 0. This rests on |l| ≤ 2u|h| in both factors.
  - `balls.cuh:208` (`ball_inv`): a is the rounded 1/h, and b is a times a number of modulus at most 1, rounded. So |b| ≤ |a| by (R2); this is step 3 of the proof for `ball_inv` in `balls.md`.
  - `arith/kernels/short_products.cuh:230, 232` (`tile_product`): a is the running sum, which starts at a large power of two times 3/2, and b collects the small rests. Needed is |b| ≤ |a| in every round, whenever the radius of the entry is finite. The page `short_products.md` proves this (`tile_product`, conclusion 6, steps 3 and 5).
  - `arith/kernels/front_kernels.cuh:72, 83, 105, 223`: nobody shows the order here, and nobody needs it. These four calls serve only proposals and the additional test with a random vector.

  If an input ball encloses nothing or the final radius is not finite, the callers claim nothing, and then they need nothing from this function.
- s and e are received by two different variables. *Caller: true in all calls.*

**Concludes.** Outputs: s and e. Nothing else is changed. s is always the result of `add_rn` for a and b.
1. If e is finite, then a, b and s are finite, s = RN(a+b), **s + e = a + b exactly**, and |e| ≤ u|s|.
2. If a, b or s is not finite, then e is not finite.
3. If a, b and s are finite, then e is finite. (No exception for |b| = Ω.)

Conclusion 2, and that s is the result of `add_rn`, hold also without the first assumption.

**Computes.** The same as `sum_exact`, with three operations instead of six: s = RN(a+b), e = RN(b − RN(s−a)).

**Why.** *Conclusion 2.* If a or b is NaN, so are s and e. If a = ±∞, then s is a or NaN, s−a is NaN, and e is NaN. If a is finite and b = ±∞, then s = b, s−a = b, and b−b is NaN. If a and b are finite and s = ±∞, then s−a = s and e = b−s = ∓∞.

*Conclusions 1 and 3.* Let a, b and s be finite, and d = a+b−s. By (ii) in the proof of `sum_exact`, s−a = b−d is in G. We show |b−d| ≤ Ω. If d = 0 this is clear. Let d ≠ 0; then a ≠ 0, |b| ≤ |a|, and |d| ≤ 2^970 (Part B there). If |b| < Ω, then |b−d| ≤ Ω − 2^971 + 2^970 < Ω. If |b| = Ω, then |a| = Ω, so a+b is 0 or ±2Ω. In the first case d = 0. In the second case s is not finite. Both are excluded.
So RN(s−a) = b−d without error, b − (b−d) = d, and d ∈ G by (i). Hence e = d is finite, s+e = a+b, and |e| ≤ u|s| by (i). Together with conclusion 2 this is conclusion 1. ∎

**Used by.** The calls listed under Assumes: `balls.cuh:130, 140, 142, 208`; `short_products.cuh:230, 232`; `front_kernels.cuh:72, 83, 105, 223`.

**Open.** Nothing.

## `prod_exact` (lines 53-59)

**Assumes.** Nothing about a and b. p and e are received by two different variables. *Caller: true at the only call.*

**Concludes.** Outputs: p and e. Nothing else is changed. p is the result of `mul_rn` for a and b.
1. e is finite exactly if p is finite.
2. If p is finite, then a and b are finite, p = RN(ab), and:
   - |ab − p − e| ≤ η/2;
   - **p + e = ab exactly**, if ab = 0 or |ab| ≥ 2^(−969);
   - e = 0, if |ab| < 2^(−1022);
   - |e| ≤ u|p|.

**Computes.** The rounded product and its error: p = RN(ab), e = RN(ab − p), the second with one rounding for the whole expression.

**Why.** *p not finite.* If a or b is NaN, or one is 0 and the other infinite, then p and e are NaN. In the other cases with an infinite factor, ab = p = ±∞, and ab − p is ∞ − ∞, so e is NaN. If a and b are finite and p = ±∞, then e is a finite number minus p, so e = ∓∞. In no case is e finite.

*p finite.* Then a, b are finite and p = RN(ab) by (R5). Put ρ = ab − p. If ab = 0, then p = ρ = e = 0. Let ab ≠ 0.

*Case 1: |ab| < 2^(−1022).* By (R4) |ρ| ≤ η/2, and so RN(ρ) = 0. So e = 0, and the four claims hold.

*Case 2: |ab| ≥ 2^(−1022).* Let t be the integer with 2^(t+52) ≤ |ab| < 2^(t+53); t ≥ −1074. By (R3) p is a multiple of 2^t, |p| ≥ 2^(t+52), and |ρ| ≤ 2^(t−1) ≤ u|p|. As |p| ≤ Ω, we have t ≤ 971 and |ρ| ≤ 2^970. So e = RN(ρ) is finite.
- *|e| ≤ u|p|.* If t ≥ −1073, then 2^(t−1) ∈ G, so |e| ≤ 2^(t−1) ≤ u|p| by (R2). If t = −1074, then |ρ| ≤ η/2 and e = 0.
- *|ab| ≥ 2^(−969).* Then t ≥ −1021. Write a = M₁·2^m and b = M₂·2^n with |M₁|, |M₂| < 2^53. From 2^(t+52) ≤ |ab| < 2^(106+m+n) we get m+n ≥ t−53. So ab, p and ρ are multiples of 2^(t−53), and t−53 ≥ −1074. As |ρ| ≤ 2^(t−1) < 2^((t−53)+53), ρ ∈ G by (R1). So e = ρ.
- *2^(−1022) ≤ |ab| < 2^(−969).* Then t ≤ −1022 and |ρ| ≤ 2^(−1023). So |e − ρ| ≤ η/2 by (R4). ∎

**Used by.** One call: `product_terms`, `arith/kernels/front_kernels.cuh:62`. Its results enter only proposals for a factor and the additional test with a random vector, so no bound of the certified run rests on this contract. `pair_prod` in `arith/kernels/balls.cuh:25-26` does the same two steps itself; there bounds do rest on them.

**Open.** Nothing.

## `warp_sum_ru` (lines 63-68)

A *warp* is a group of 32 threads that run together. Thread number k of a warp, 0 ≤ k ≤ 31, calls the function with its own number x_k.

**Assumes.**
- All 32 threads of the warp make this call together. *Caller:*
  - `block_sum_ru`, lines 74 and 83: its own assumption.
  - `arith/kernels/front_kernels.cuh:469`: 256 threads (`:510, 513`); the conditions at `:452-454` are the same for the whole block.
  - `arith/kernels/residue_product.cu:271`: 128 threads (`:476`); the early return at `:266` depends only on the row, and one warp has one row.
  - `residue_product.cu:377`: 128 threads (`:449, 451`); the early return at `:334` depends only on the row. The loop exit at `:340` is taken by all 32 threads or by none, because the padded length is a multiple of 128 (`arith/residue_product.py:28, 381`).
- Every x_k is in P: not negative and not −∞. It may be +∞ or NaN. *Caller:*
  - `front_kernels.cuh:469`: a sum of absolute values, rounded upwards, times a weight ≥ 0, so (R6) applies. The weights are 0, 1 or the column weights. Column weights are given at `arith/front.py:439, 441, 474, 476`, `cells/elimination.py:243, 244` and `cells/block_zero.py:180, 182` (from `:458`); all are powers of two.
  - `residue_product.cu:271`: from `row_square_sum`, a sum of squares that starts at 0, rounded upwards.
  - `residue_product.cu:377`: the same, for the squares of the rests (`:363`).
- *Specification (`Audit/Common/Assumptions.md`, section 3):* the exchange operation of CUDA gives thread k the number that thread k ⊕ m holds. Here ⊕ is addition of the binary digits without carry, and m is the distance of the step.

**Concludes.** Output: one number s for each thread. Nothing else is changed. For **every** thread of the warp:
- s is in P: not negative and not −∞;
- if s is finite, then all x₀, …, x₃₁ are finite and **s ≥ x₀ + … + x₃₁** (exact sum).

A consequence: s = 0 only if all x_k are 0, because the x_k are then finite, ≥ 0, and their sum is ≤ 0. Nothing is said about how much too large s is; no caller needs it.
Example that satisfies all assumptions: all x_k = 1; then every thread gets 32.

**Computes.** The sum of the 32 numbers, never below the exact sum. In five steps, with m = 16, 8, 4, 2, 1, every thread replaces its number by RU(own number + number of thread k ⊕ m).

**Why.** Let v_k be the number of thread k after the steps down to the distance m = 2^j, and let C_j(k) be the set of the threads k ⊕ i, where i runs through the multiples of 2^j from 0 to 31. Before the first step put v_k = x_k and C₅(k) = {k}.

*Claim:* v_k ∈ P, and if v_k is finite, then all x_i with i ∈ C_j(k) are finite and v_k is at least their sum.

Before the first step this is the assumption. Suppose it holds for j+1, and the step has the distance 2^j. A multiple i of 2^j below 32 is either a multiple of 2^(j+1), or it is 2^j ⊕ i' with such a multiple i'. So C_j(k) is the union of C_(j+1)(k) and C_(j+1)(k ⊕ 2^j), and the two sets are disjoint. The new number of thread k is the sum, rounded upwards, of the two old numbers that belong to these sets. By (R6) it is in P. If it is finite, both old numbers are finite, and it is at least their sum. With the claim for j+1, all x_i in both sets are finite, and the new number is at least their sum. As the sets are disjoint, no x_i is counted twice; as their union is C_j(k), none is left out.

After the last step j = 0, and C₀(k) consists of all 32 threads, for every k. ∎

**Used by.** `block_sum_ru` 74, 83 (the second time with the results of all threads, so the conclusion is needed for every thread, not only for thread 0); `abs_sums_kernel`, `front_kernels.cuh:469`; `row_norms_by_warp`, `residue_product.cu:271`; `row_integers`, `residue_product.cu:377`. The last three read the result of thread 0.

**Open.** Nothing.

## `block_sum_ru` (lines 72-84)

A *block* is a group of B threads, numbered from 0. Its warps are the groups of 32 consecutive numbers; W = B/32 is their number. Thread number τ calls the function with its own number x_τ and with an array that all threads of the block share.

**Assumes.**
- B is a multiple of 32 and at most 1024, and the block has one dimension. *Caller: the only launch is `arith/kernels/residue_product.cu:479`, with B = 256, so W = 8.*
- All threads of the block make the call. *Caller `residue_product.cu:286`: there is no return before this line.*
- The shared array has at least W places, and nobody else uses it during the call. *Caller: 32 places, `residue_product.cu:281`; it is used only in this call.*
- Every x_τ is in P: not negative and not −∞. *Caller: from `row_square_sum`, a sum of squares that starts at 0, rounded upwards (`residue_product.cu:284`).*
- *Specification (`Audit/Common/Assumptions.md`, section 3):* warps consist of threads with consecutive numbers. No thread passes a barrier before all threads of the block have reached it, and then each thread sees what the others wrote into shared memory before the barrier.

**Concludes.** Outputs: one number s for each thread, and the shared array.
- For **every** thread of the block, s is in P. If s is finite, then all B numbers x_τ are finite and **s ≥ the exact sum of all x_τ**.
- The places 0, …, W−1 of the shared array are overwritten with upper bounds, in the same sense, for the sums over the single warps. The other places are not changed. The caller does not read the array afterwards.

Example that satisfies all assumptions: B = 256 and all x_τ = 1; then every y_w is 32 and every thread gets 256.

**Computes.** The sum of all numbers of the block, never below the exact sum:
1. each warp adds its 32 numbers with `warp_sum_ru`;
2. the first thread of warp w writes the result y_w into place w;
3. in every warp, thread k takes y_k if k < W, and 0 otherwise; then the warp adds these 32 numbers with `warp_sum_ru`.

**Why.** Only the contract of `warp_sum_ru` is used.

*Step 1.* All 32 threads of each warp call it, with numbers in P. So for each warp w: y_w ∈ P, and if y_w is finite, all x_τ of warp w are finite and y_w is at least their sum.

*Step 2.* Exactly one thread writes to each of the places 0, …, W−1, so no two writes meet, and nobody writes outside of the array. The first barrier separates these writes from anything before. After the second barrier every thread reads the finished values.

*Step 3.* W ≤ 32, so every y_w is taken by exactly one thread of each warp, namely thread k = w. The 32 numbers of a warp are y₀, …, y_(W−1) and 32 − W zeros; all are in P. By the contract s ∈ P. If s is finite, all y_w are finite and s ≥ y₀ + … + y_(W−1). By step 1 all x_τ are finite, and this sum is at least the sum over all warps, that is, over all threads. ∎

**Used by.** `row_norms_by_block`, `arith/kernels/residue_product.cu:286`, for rows with more than 2048 real numbers (`:475`). Thread 0 takes the root, rounded upwards (`:243`).

**Open.** Nothing.

## Other functions

None. The file has no function besides these fourteen. Its remaining lines define three names for integer types and one abbreviation for the kind of a function.
