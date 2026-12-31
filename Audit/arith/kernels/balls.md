# arith/kernels/balls.cuh

Arithmetic with numbers that carry a bound of their error, on the graphics card. A stored number is a pair h + l of two doubles; the bound is a third double, the radius.
The file adds, multiplies and inverts such balls, scales them by powers of two, and applies tables and matrices to them (four kernels, that is, programs that are started from Python).
The results go to `arith/balls.py`, which builds larger kernels from these functions, and from there to `orbit/`, `bounds/`, `defect/`, `adjoint/` and `cells/`.
No function here stops, and none reports a failure. If a computation leaves the range of the doubles, the radius or the words are no longer finite.
Sections stand in the order of the source. The shortest way to `ball_inv` is: words and facts, `pair_sum`, `pair_prod`, `mid_bound`, `ball_bound_R`, `ball_add`, `product_radius`, `ball_mul`, `ball_inv`.
**Names.** A name in the source can stand for several functions. Here R means real and C complex: `ball_mul_CR` multiplies a complex ball by a real one.

## Words and facts used on this page

**Numbers.** u = 2^-53, η = 2^-1074, Ω = 2^1024 − 2^971. RN is rounding to nearest, RU rounding upwards. G is the set of all doubles, without an upper limit for the size. P is the set of doubles that are finite and ≥ 0, or +∞, or NaN ("not a number"). The page `exact_arith.md` defines them and proves the facts (R1) to (R6), which are used here. "Not finite" means +∞, −∞ or NaN. All operations are the rounded ones of `arith/kernels/exact_arith.cuh`. *Specification: IEEE 754 and CUDA. The compiler does not merge a product and a sum: flag at `arith/build.py:23`.*

**Whole numbers.** Sizes and places are treated as exact. They are formed with 64 bits, except where a section says otherwise, and a place that is used lies in an array on the card, so it is far below 2^63. *Memory:* the number of blocks is computed with 64 bits and handed to the card as a 32-bit number. For 2^31 blocks of 128 threads the output of a kernel would have more than 2^38 entries of at least 24 bytes, that is 6 million million bytes; no card holds this.

**A ball.** A real ball is a triple a = (h, l, r): high word, low word, radius. A complex ball (h, l, h₂, l₂, r) has a pair for the real part, a pair for the imaginary part, and one radius. In the source these are the types `RBall` and `CBall`. Its *midpoint* is h + l, or (h + l) + i(h₂ + l₂). A real ball is treated below as a ball with one part.

**The ball encloses x** if the radius r is in P, and, *if r is finite*, the following holds. For a part c let x_c be this part of x. Let D ≥ 0 be the distance between x and the midpoint, taken over the parts with finite high word: D² = Σ (x_c − h_c − l_c)².
- (a) If h_c is finite, then l_c is finite and *small*: |l_c| ≤ u|h_c|; or there is a power of two w ≥ η such that h_c and l_c are integer multiples of w, u|h_c| > w/2, |l_c| < u|h_c| + w, and one of the two: r ≥ 2^74·w, or r ≥ D + 2w.
- (b) If h_c = +∞ and l_c is finite, then x_c ≥ −r. If h_c = −∞ and l_c is finite, then x_c ≤ r.
- (c) D ≤ r.

If r is +∞ or NaN, nothing is claimed about x and about the words.

**A complex ball encloses x in the weaker sense** if r is in P and the following holds. If r and both high words are finite, then the low words are finite, |l_c| ≤ 2u|h_c| for both parts, and |x − midpoint| ≤ r. This follows from "encloses" by (B1) and (c). It is weaker in two ways: an excess of the low word is allowed whatever the radius is, also for radius 0; and nothing is claimed as soon as one of the two high words is not finite. (In Lean: `EnclosesLow`.) It is enough for `ball_add_CC` and for the target of `accumulate_kernel`, and only these two sections use it. The program needs it once: at `cells/elimination.py:230-234` two words are used again as a ball with radius 0, and only |l| ≤ 2u|h| is known of them.

**Two points that every reader of a ball must know.**

1. **A finite radius does not mean a finite high word.** Take `ball_mul_RR` with a = b = (2^512, 0, 0). The product 2^1024 is above Ω. The result is (NaN, NaN, r) with r ≈ 2^921, a finite number. The sum of a = (Ω, (2^53 − 1)·2^918, 0) and b = (0, 0, 0) is (+∞, NaN, r) with r ≈ 2^920. In such a case the ball says nothing about x. So this is no fault of the functions here. But a function that reads the high word, or uses |h| + |l| + r as a bound of |x|, must know that h is finite. There are three ways: a test; the word enters a bound that is then tested to be finite (`ball_bound_R` does this); or `ball_inv`, whose result has finite words whenever its radius is finite.
2. **The radius is never −∞.** It is in P. Every radius here is made from numbers in P by sums and products rounded upwards, and by (R6) the result is again in P. The point matters: a ball with radius −∞ would claim nothing, and yet it would pass a test "r < c".

Clause (b) is there for one reader. `upper_end` in `orbit/box.py:302-305` takes max(h, 0) + |l| + r as an upper bound without a test of h. For h = −∞ and finite l and r this is a finite number (unless |l| + r overflows), and clause (b) makes it right. Only `ball_scale2` can produce such a ball from finite words.

**Why "small" has two cases.** With |l| ≤ u|h| alone, `ball_scale2` would break the rule: it rounds h and l separately, and near 0 the low word can be rounded up. With |l| ≤ 2u|h| alone, `ball_mul` would be wrong. Example: a = (1 + 2^-51, (1 + 2^-51)·2^-52, 0) and b = (4 − 2^-51, l, 0), where l is 2^-51 times the hexadecimal number 1.f534f97afb96a; both low words are ≤ 2u times the high word. The error of the product is 1.218 times the computed radius. So the second case also asks that the radius pays for the excess.

**Facts.** All letters are real numbers.

- **(F1)** *|RN(x) − x| ≤ u|x| if x = 0 or |x| ≥ 2^-1022. For all x, |RN(x) − x| ≤ max(u|x|, η/2). If |x| ≤ 2^(j+1) with j ≥ −1022, then |RN(x) − x| ≤ u·2^j.* Let 2^(t+52) ≤ |x| < 2^(t+53). For t ≥ −1074 (R3) gives the error ≤ 2^(t−1) = u·2^(t+52), and this is ≤ u|x|. If |x| < 2^-1022, the error is ≤ η/2 by (R4), and η/2 = u·2^-1022. If |x| = 2^(j+1), there is no error; otherwise t + 52 ≤ j.
- **(F2)** *If a, b ∈ G, then |RN(a+b) − (a+b)| ≤ u|a+b|, and the error is 0 if |a+b| ≤ 2^-1021.* a + b is a multiple of η. If |a+b| ≤ 2^-1021, then a + b ∈ G by (R1). Otherwise (F1).
- **(F3)** *Let h ∈ G and f = ±2^j. If hf is a multiple of η, or |hf| ≥ 2^-1022, then hf ∈ G. In any case |RN(hf) − hf| ≤ η/2.* Write h = M·2^e with |M| < 2^53. If |hf| ≥ 2^-1022, write it as M'·2^k with 2^52 ≤ |M'| < 2^53; then k ≥ −1074. If hf is a multiple of η below 2^-1022, use (R1). The last claim is (R4).
- **(F4)** *Let a number be made from numbers in P by sums, products and fused multiply-adds, all rounded upwards. Then it is in P. If it is finite, all numbers that went into it are finite, and it is at least the exact value. If it is 0, the exact value is 0.* This is (R6), applied step by step. The last claim follows because the result is at least the exact value, which is ≥ 0.

**Facts about balls.** Let a enclose x, and let r and all high words be finite. Then all words are finite by (a). Write x° for the midpoint, m = Σ|h_c| (one or two terms), s = r − D ≥ 0, and e_a = Σ max(|l_c| − u|h_c|, 0), the *excess* of the low words.

- **(B1)** *|l_c| ≤ (2−u)u|h_c|. So l_c = 0 if h_c = 0. Also m/2 ≤ |x°| ≤ (1 + 2u − u²)m.* The first claim is clear if |l_c| ≤ u|h_c|. Otherwise let M = |h_c|/w and k = |l_c|/w, two integers with uM > 1/2 and k < uM + 1. So M ≥ 2^52 + 1. If uM < 1, then k = 1, and (2−u)uM ≥ (2−u)(1/2 + u) > 1. If M = 2^53, then k ≤ 1. If M = 2^53 + 1, then k ≤ 2 and (2−u)(1+u) = 2 + u − u² > 2. If M ≥ 2^53 + 2, then uM(1−u) ≥ (1+2u)(1−u) > 1, so uM + 1 < (2−u)uM. The upper bound for |x°| follows by adding the parts. For the lower bound, |x°| ≥ (1−2u)·(Σh_c²)^(1/2) ≥ (1−2u)m/√2.
- **(B2)** *e_a ≤ 2^-73·r + s.* For a part with excess the excess is below w. If r ≥ 2^74·w, it is below 2^-74·r. If r ≥ D + 2w, it is below s/2. There are at most two parts.
- **(B3)** *If a part is copied into a new ball with radius r' and distance D', and r' ≥ r and r' − D' ≥ r − D, then its low word is still small.* In the condition only r and r − D changed, and both did not decrease. Likewise (b) stays true if r' ≥ r.
- **(B4)** *|x| ≤ (1+2u)m + r.* By (B1) and (c).
- **(B5), the product of two balls.** *Let b enclose y, also with finite radius and words; the letters of b are r_b, m_b, D_b, s_b, e_b. Let A ≥ (1+2u)m_a and B ≥ (1+2u)m_b. Then*
  A·r_b + B·r_a + r_a·r_b ≥ |xy − x°y°| + 4100u(e_a·m_b + e_b·m_a).
  Proof. xy − x°y° = x°(y−y°) + (x−x°)y° + (x−x°)(y−y°), so its modulus is at most |x°|D_b + |y°|D_a + D_a·D_b. By (B1), (1+2u)m_a − |x°| ≥ u²m_a. So
  A·r_b − |x°|D_b ≥ u²m_a·r_b + |x°|·s_b ≥ u²m_a·r_b + m_a·s_b/2.
  By (B2), 4100u·e_b·m_a ≤ 4100u·2^-73·r_b·m_a + 4100u·s_b·m_a. Here 4100u·2^-73 = 4100·2^-20·u² < u², and 4100u < 1/2. So this is at most the right side above. The same holds with a and b exchanged. Finally r_a·r_b ≥ D_a·D_b. ∎

**Who supplies "the ball encloses x"?** Several sections say *caller: the operands*. This is the argument. The callers are the generated kernels: `FusedKernel` in `arith/balls.py` writes a program from a formula, with one line for each operation (`:526-564`, table of names `:21-33`, frame of the text `:674-720`). An operand in this program is one of three things.
- *The result of an earlier line.* Then the section of that function on this page concludes it.
- *A constant,* a rational number p, stored by `rational_to_ball` (`arith/balls.py:203-220`) as h = RN(p), l = RN(p − h), r ≥ |p − h − l|. *Test:* |l| ≤ u|h| (`arith/balls.py:215`; u|h| is rounded there). It never fails, and the exact |l| ≤ u|h| always holds. For let 2v be the spacing of the doubles at h, so |p−h| ≤ v ≤ u|h| if |h| ≥ 2^-1021. If v ≥ η, v is a double, so |l| ≤ v. If v = η/2, then l = 0 by (R4). The two parts of a complex constant get one radius, at least the sum of the two (`arith/balls.py:556`). The last step to the next double also covers the rounding of the sum. If p is too large for a double, Python raises an error and there is no kernel.
- *A stored matrix (a leaf).* `Ball.leaf` (`arith/balls.py:256-266`) tests only the layout. `Ball.from_data` (`arith/balls.py:269-284`) tests that h is finite, |l| ≤ RN(u|h|) and r ≥ 0; NaN fails each of these tests. **The tests do not give the whole condition.** That r is large enough for the number x is the duty of the function that made the ball. And for |h| < 2^-969 the rounded bound RN(u|h|) can be larger than u|h|. Then "small" needs in addition r ≥ D + 2η (take w = η; in Lean `Encloses.of_rounded_test` in `Audit/Common/Ball.lean`). The balls from interval arithmetic have it, because `ball_pair` (`bounds/arb_tables.py:16-21`) adds 10^-320 > 2000η to the radius. The page of each file that makes leaves must conclude "encloses", with these two points. The files that build a leaf from its parts are: `adjoint/second_model.py`, `arith/backends.py`, `arith/balls.py`, `bounds/arb_tables.py`, `bounds/second_model_state.py`, `cells/block_leaves.py`, `cells/block_zero.py`, `cells/cell_form.py`, `cells/elimination.py`, `defect/defect.py`, `defect/projected.py`, `orbit/box.py`, `orbit/cell_grid.py`, `orbit/defect_program.py`, `orbit/polynomials.py`, `orbit/suprema.py`, `orbit/torus.py`. Other files make leaves through a function of these, and owe the same for the numbers that they hand over:
  - `ball_vector` (`bounds/arb_tables.py:24-27`) is called at `bounds/cell_polynomials.py:88-90` and `bounds/traced_modes.py:258-263`. It gives balls around the intervals that it gets. The caller owes that each interval contains the wanted number.
  - `BallBackend.data` (`arith/backends.py:215-218`) stores an array of doubles with l = 0 and r = 0. Where the double is finite, this ball encloses the double itself and no other number. Where a part is not finite, the ball still encloses the number in which this part is replaced by 0. So the ball matrix always encloses one exact matrix, and no finite test is needed for this (`arith/backends.md`, `BallBackend.data`, conclusion 2). A caller that means a given number owes that the double is exactly this number, and so that it is finite. It is called at `cells/band_closing.py:47, 49, 63, 64, 334, 342, 530`, `cells/cell_geometry.py:360`, `cells/field_products.py:55` and at more places; the page `arith/backends.md` lists all of them.

## `pair_sum` (lines 14-20)

**Assumes.** al and bl have modulus ≤ 2^1000 if they are finite. *Caller.*
- `ball_add` (89, 97, 98, 107): if the ball has a finite radius and the high word is finite, |l| ≤ 2u|h| ≤ 2^972 by (B1). If the radius is not finite, `ball_add` claims nothing and needs nothing from here.
- `ball_mul_CC` (156, 159): the low words are the error terms of `pair_prod`, of modulus ≤ 2^1000 by conclusion 5 there.
- The kernel text in `cells/block_zero.py:101`: one low word is again an error term of `pair_prod`; the other is the stored low word of the target. That page must conclude that it is ≤ 2u times its high word.

**Concludes.** Outputs: h and l. Let T = |ah| + |bh|.
1. If h is finite, then all four inputs and l are finite, |l| ≤ u|h|, and
 |h + l − (ah+al+bh+bl)| ≤ (2+u)u|al+bl| + u²|ah+bh|.
2. If h is finite, |al| ≤ 2u|ah| and |bl| ≤ 2u|bh|, then |h + l − (ah+al+bh+bl)| ≤ 4u²T.
3. If h is not finite, then l is not finite.

**Computes.** The sum of two pairs.
- s + t = ah + bh without error (`sum_exact`), and z = RN(al + bl)
- v = RN(t + z)
- h + l = s + v without error (`sum_exact`)

**Why.** *Finite numbers.* Let h be finite. Then s and v are finite by (R5), so t and z are finite, so al and bl are finite. As t is finite, ah and bh are finite and s + t = ah + bh, |t| ≤ u|s| (`sum_exact`, 1). So |t| ≤ 2^971 and |z| ≤ 2^1002, hence |v| < Ω, and l is finite (`sum_exact`, 3). Then h + l = s + v and |l| ≤ u|h|. Conclusion 3 is `sum_exact`, 2.

*Conclusion 1.* The error is h + l − (…) = [v − t − z] + [z − al − bl]. By (F2) it is at most u|t+z| + u|al+bl|. By (F2) also |t| ≤ u|ah+bh| and |z| ≤ (1+u)|al+bl|. Adding gives the claim.

*Conclusion 2.* If T = 0, all numbers are 0. Otherwise let 2^k ≤ T < 2^(k+1).
- *k ≤ −1022.* Then |ah+bh| ≤ T < 2^-1021, so t = 0 by (F2). |al+bl| ≤ 2uT < 2^-1021, so z has no error, and v = RN(z) = z. The error is 0.
- *k ≥ −1021.* First, |al+bl| ≤ 2uT < 4u·2^k. So the error of z is at most 2u²·2^k: by (F1) if 2u·2^k ≥ 2^-1022, and otherwise it is 0 by (F2). Next, |ah+bh| < 2^(k+1), so |t| ≤ u·2^k by (F1).
 If T < (3/2)·2^k: |al+bl| ≤ 3u·2^k. This bound is in G, since 3u·2^k ≥ 3η, so |z| ≤ 3u·2^k and |t+z| ≤ 4u·2^k. The error of v is at most 2u²·2^k, again by (F1) or (F2). Together at most 4u²·2^k ≤ 4u²T.
 If T ≥ (3/2)·2^k: |z| ≤ 4u·2^k, |t+z| ≤ 5u·2^k < 8u·2^k, and the error of v is at most 4u²·2^k. Together at most 6u²·2^k ≤ 4u²T. ∎

**Used by.** Lines 89, 97, 98, 107, 156, 159; `cells/block_zero.py:101`.

**Open.** Nothing.

## `pair_prod` (lines 23-30)

**Assumes.** If ah, al are finite, then |al| ≤ αu|ah| with some 0 ≤ α ≤ 2; if bh, bl are finite, |bl| ≤ βu|bh| with 0 ≤ β ≤ 2. *Caller.*
- `ball_mul` (129, 139, 141, 154, 155, 157, 158): by (B1), whenever the radius of the product is finite. Otherwise nothing is claimed.
- `pair_fma_unnormalised` (36): the same assumption stands there.
- The kernel text in `cells/block_zero.py:100`: the first factor has low word 0, so α = 0. That the stored low word of the second factor is ≤ 2u times its high word must be concluded on that page.

**Concludes.** Outputs: p and e. Let Q = |ah·bh|, e_a = max(|al| − u|ah|, 0) and e_b = max(|bl| − u|bh|, 0).
1. If e is finite, all four inputs and p are finite.
2. If e is finite: |p + e − (ah+al)(bh+bl)| ≤ [2 + 2α + β + αβ + u(1+α)]u²Q + 2η. For α = β = 2 the bracket is 12 + 3u.
3. If e is finite: in terms of the excess, the same error is ≤ (6+3u)u²Q + 4u·e_a|bh| + 2u·e_b|ah| + 2η.
4. If e is finite: |e| ≤ (1+u)²u(1+α+β)Q + 3η, and |e| ≤ (1+u)²[3uQ + e_a|bh| + e_b|ah|] + 3η.
5. If e is finite: |e| ≤ |p|, or p = e = 0. Also |e| ≤ 2^1000.
6. If all four inputs are finite and Q = 0, then p = e = 0.

If e is not finite, nothing is claimed, except by 6. *Example:* ah = bh = 2^600, al = bl = 0. The product is above Ω, p = +∞ and e = −∞.

**Computes.** The product of two pairs, without the product of the low words.
- p = RN(ah·bh), and f₁ = RN(ah·bh − p), the error of p
- f₂ = RN(al·bh + f₁)
- e = RN(ah·bl + f₂)

**Why.** In steps 2 to 5 let e be finite. Then all inputs and p are finite by 1.

*1.* By (R5), applied to e, then f₂, then f₁.

*2.* Let d₁, d₂, d₃ be the errors of f₁, f₂, e. Inserting the definitions, p + e − (ah+al)(bh+bl) = d₁ + d₂ + d₃ − al·bl.
- p has error ≤ uQ + η/2 by (F1). The page `exact_arith.md` shows for `prod_exact` that |d₁| ≤ η/2. So |f₁| ≤ uQ + η.
- |al·bh + f₁| ≤ (1+α)uQ + η, so |d₂| ≤ (1+α)u²Q + uη + η/2.
- |f₂| ≤ (1+u)[(1+α)uQ + η] + η/2, so |ah·bl + f₂| ≤ [β + (1+u)(1+α)]uQ + (1+u)η + η/2, and |d₃| ≤ u times this, plus η/2.
- |al·bl| ≤ αβu²Q.

The factors of u²Q add up to (1+α) + β + (1+u)(1+α) + αβ, as claimed. The terms with η add up to (3/2)η + uη(5/2 + u) ≤ 2η.

*3.* Take α = 1 + α' with α' = e_a/(u|ah|) and β = 1 + β' with β' = e_b/(u|bh|); put 0 for 0/0. These are allowed values, 0 ≤ α', β' ≤ 1. The bracket is 6 + 3α' + 2β' + α'β' + 2u + uα' ≤ 6 + 3u + 4α' + 2β'. And α'·u²Q = u·e_a|bh|, β'·u²Q = u·e_b|ah|.

*4.* |e| ≤ (1+u)|ah·bl + f₂| + η/2, and β + (1+u)(1+α) ≤ (1+u)(1+α+β). The η-terms are (1+u)(3/2 + u)η + η/2 ≤ 3η. The second form is the first with the α, β of step 3.

*6.* Let all inputs be finite and Q = 0. Then p = 0 and f₁ = 0. If ah = 0, then al = 0, so f₂ = 0 and e = 0. If bh = 0, then bl = 0, and again e = 0.

*5.* If Q = 0, use 6.
If 0 < Q ≤ 2^-1023: ah·bh − p has modulus ≤ η/2, so f₁ = 0 by (R4). |al·bh| ≤ 2uQ ≤ η/2, so f₂ = 0. |ah·bl| ≤ η/2, so e = 0.
If Q > 2^-1023: η < 2^-51·Q. By 4, |e| ≤ 5(1+u)²uQ + 3·2^-51·Q < Q/4, and |p| ≥ Q − uQ − η/2 > Q/2.
As p is finite, Q < 2^1024, so |e| ≤ 6u·2^1024 + 3η < 2^1000. ∎

**Used by.** Lines 36, 129, 139, 141, 154, 155, 157, 158; `cells/block_zero.py:100`.

**Open.** Nothing.

## `pair_fma_unnormalised` (lines 33-39)

This is one step of a long sum Σ (ah_k + al_k)(bh_k + bl_k). The callers use the whole loop. So the contract is about the loop.

**Assumes.** The loop has n ≤ 4095 steps, starts with gh = gl = 0, and is followed by one `sum_exact` of gh and gl, with result (h, l). In each step, if the high words are finite, |al| ≤ 2u|ah| and |bl| ≤ 2u|bh|. *Caller.*
- `band_kernel` (311, 312, end 323, 324, 329): n = `KLEN` ≤ 4095, see there; low words of the table and of the coefficients, see there.
- `short_product_columns` (354, 355, 357, 358, end 379, 380, 385): n ≤ 2·2047, see there; low words by (B1).

**Concludes.** Outputs of one step: gh and gl. Let Q_k = |ah_k·bh_k|, let e_ak, e_bk be the excess as in `pair_prod`, and X_n = 9 + 4n + n(n+1)/2.
1. If h is finite, then all inputs of all steps, all numbers of the loop, and l are finite, and |l| ≤ u|h|.
2. If h is finite, the error |h + l − Σ(ah_k+al_k)(bh_k+bl_k)| is at most
 (1+u)^(n+2)·[X_n·u²·ΣQ_k + (n+5)·u·Σ(e_ak|bh_k| + e_bk|ah_k|)] + 2^-1060.
3. If h is not finite, l is not finite. If Q_k = 0 for all k, then gh = gl = 0 at the end.

**Computes.** One step, from (g, g') to (g_new, g'_new):
- p + e ≈ (ah+al)(bh+bl) by `pair_prod`
- g_new + t = g + p without error (`sum_exact`)
- z = RN(t + e), and g'_new = RN(g' + z)

The pair is not put in order after each step; that is done once, at the end.

**Why.** *Finite numbers.* If h is finite, the last g and g' are finite. By (R5) a number g or g' that is not finite stays so in all later steps. So all g, g', z, t, e are finite; then all p and all inputs, by `sum_exact` and `pair_prod`, 1.

*Notation.* An index k means the step. Let q_k = Q_k + 2^-1015 and S_k = q_1 + … + q_k. Let σ_k = (e_ak|bh_k| + e_bk|ah_k|)/(uQ_k), or 0 if Q_k = 0. So 0 ≤ σ_k ≤ 2, and in `pair_prod` one can take 1 + α + β = 3 + σ_k. Let V_k = S_k + (3+σ_k)q_k.

*Sizes.*
- |p_k| ≤ (1+u)Q_k + η/2 ≤ (1+u)q_k. The step g_k = RN(g_(k−1) + p_k) multiplies by at most 1+u. By induction |g_(k−1) + p_k| ≤ Σ_(i≤k) (1+u)^(k−i+1)·q_i ≤ (1+u)^k·S_k. So |t_k| ≤ u(1+u)^k·S_k by (F2).
- |e_k| ≤ (1+u)²u(3+σ_k)Q_k + 3η ≤ (1+u)²u(3+σ_k)q_k, because 3u·2^-1015 = 192η.
- So |t_k + e_k| ≤ u(1+u)^(k+1)·V_k. The error of z_k is ≤ u²(1+u)^(k+1)·V_k, and |z_k| ≤ u(1+u)^(k+2)·V_k.
- |g'_(k−1) + z_k| ≤ Σ_(j≤k) (1+u)^(k−j)|z_j| ≤ u(1+u)^(k+2)·Σ_(j≤k) V_j. The error of g'_k is ≤ u times this. For k = 1 it is 0, since g'_0 = 0.

*The last sum is exact.* p_k is finite, so Q_k < 2^1025 and S_n < 2^12·2^1026. ΣV_k ≤ (n+5)S_n < 2^1051. So |g'_n| ≤ u(1+u)^(n+3)·2^1051 < 2^999 < Ω. By `sum_exact`, 3 and 1, l is finite, h + l = g_n + g'_n and |l| ≤ u|h|. Conclusion 3, first part, is `sum_exact`, 2; the second part is `pair_prod`, 5.

*Sum of the errors.* g_n + g'_n = Σ(p_k + e_k) + the errors of all z_k and g'_k. With `pair_prod`, 3 for each product, the whole error is at most u²(1+u)^(n+2)·W + 2nη, where
 W = Σ_k V_k + Σ_(k≥2) Σ_(j≤k) V_j + Σ_k (6 + 4σ_k)q_k.
Write S = S_n and R = Σσ_k·q_k. Then Σ_k V_k ≤ (n+3)S + R. For each k, Σ_(j≤k) V_j ≤ kS + 3S + R; the sum over k = 2…n is ≤ [n(n+1)/2 + 3n]S + nR. So
 W ≤ [n + 3 + n(n+1)/2 + 3n + 6]S + (1 + n + 4)R = X_n·S + (n+5)·R.

*Back to Q_k.* S = ΣQ_k + n·2^-1015, and u²R = uΣ(e_ak|bh_k| + e_bk|ah_k|) + u²·Σσ_k·2^-1015. The extra terms are at most 2^-1015·n·u²(1+u)^(n+2)(X_n + 2(n+5)) < 2^-1080 for n ≤ 4095, as X_n < 2^24. Also 2nη < 2^-1060 − 2^-1080. ∎

**Used by.** Lines 311, 312, 354, 355, 357, 358.

**Open.** Nothing.

## `mag_R` (lines 44-44)

Exact: the modulus of the high word, |h|. It is in P for every h, and it is finite exactly if h is finite. No assumption. Used in lines 51, 90, 108, 131, 143, 220.

## `mag_C` (lines 45-45)

**Assumes.** Nothing.

**Concludes.** One output, in P. If it is finite, both high words are finite and it is ≥ |h| + |h₂|. If it is 0, both are 0. If a high word is not finite, it is not finite.

**Computes.** RU(|h| + |h₂|). This is a bound of the modulus of the complex number h + ih₂, and it is what the error bounds need. **Why.** (F4); and an infinite or undefined term makes the sum infinite or undefined.

**Used by.** Lines 99, 143, 160, 220, 305, 347, 352, 455; `arith/kernels/short_products.cuh:278`. Lines 353 and 455 and the last place test whether the result and the radius are exactly 0. Then the ball encloses only 0, by (B1) and (c).

**Open.** Nothing.

## `mid_bound` (lines 48-48)

**Assumes.** m is in P. *Caller.* Lines 51, 120, 121, 210, 348, 362 and `arith/kernels/short_products.cuh:147, 154` give a modulus of a high word, or such a sum rounded upwards (`mag_R`, `mag_C`).

**Concludes.** One output, in P. If it is finite, then m is finite and the result is ≥ (1+2u)m. If m = |h| or m ≥ Σ|h_c| for a ball that encloses a number with finite radius and finite high words, the result is ≥ |midpoint|. If m = 0, the result is 0.

**Computes.** A bound of |h + l| from |h| alone: RU(2^-52·m + m), with one rounding. **Why.** 2^-52 = 2u and (F4); for the midpoint (B1).

**Used by.** The lines above.

**Open.** Nothing.

## `ball_bound_R` (lines 51-51)

**Assumes.** The radius is in P. For conclusion 2, a encloses x. *Caller: only `ball_inv`, line 209; the ball there comes from `ball_add_RR`.*

**Concludes.** One output, R, in P.
1. If R is finite, h and r are finite.
2. If R is finite and a encloses x, then |x| ≤ R.

**Computes.** An upper bound of |x|: RU(M + r) with M = `mid_bound`(|h|). **Why.** *1* is (F4). *2.* By 1 and (F4), R ≥ (1+2u)|h| + r, and this is ≥ |x| by (B4). Here no test of h is needed, because h itself enters the bound.

**Used by.** Line 209.

**Open.** Nothing.

## `ball_neg_R` (lines 56-56)

Exact: (−h, −l, r). If a encloses x, the result encloses −x: all conditions are symmetric, and in (b) the two cases change places. Midpoint, finite words and radius are kept. No other assumption. Called in lines 207 and 209, and by the generated kernel for `-` of a real formula (`arith/balls.py:351`).

## `ball_neg_C` (lines 57-57)

Exact: the four words change sign, the radius stays. If a encloses x, the result encloses −x, for the same reason. Called by the generated kernel (`arith/balls.py:351`).

## `ball_conj_C` (lines 60-60)

Exact: the two words of the imaginary part change sign. If a encloses x, the result encloses the complex conjugate of x. D is unchanged; the conditions for the imaginary part are symmetric. Called in lines 351 and 454 (so that a stored matrix can be used as its adjoint) and by the generated kernel (`arith/balls.py:354`).

## `ball_times_i_R` (lines 63-63)

Exact: (0, 0, h, l, r). If a encloses the real number x, the result encloses ix. The real part is exactly 0 and adds nothing to D. Called by the generated kernel: a product with a constant ic is made as (product with c), then times i (`arith/balls.py:403`).

## `ball_times_i_C` (lines 64-64)

Exact: (−h₂, −l₂, h, l, r). If a encloses x, the result encloses ix. The parts change places and one changes sign, so D and all conditions stay. Called as `ball_times_i_R`.

## `ball_re_R` (lines 66-66)

Exact: the ball itself. If a encloses the real number x, so does the result. It *is* called: some places ask for the real part of a formula that can be real already (`orbit/box.py:179, 581, 626, 990`, `orbit/suprema.py:144`, `orbit/torus.py:209`, `adjoint/second_model.py:77`).

## `ball_re_C` (lines 67-67)

Exact: (h, l, r). If a encloses x, the result encloses Re x. The new distance D' is at most D, and r is the same, so (c) holds and (a), (b) hold by (B3). Called in line 459 and by the generated kernel (`arith/balls.py:358` and the places named at `ball_re_R`).

## `ball_im` (lines 68-68)

Exact: (h₂, l₂, r). If a encloses x, the result encloses Im x, as for `ball_re_C`. Called by the generated kernel (`arith/balls.py:362`).

## `ball_to_complex_C` (lines 70-70)

Exact: the ball itself. It *is* called: some places ask for a complex result of a formula that can be complex already (`orbit/defect_program.py:227`, `bounds/cell_polynomials.py:133`, `adjoint/adjoint_defect.py:158`).

## `ball_to_complex_R` (lines 71-71)

Exact: (h, l, 0, 0, r). If a encloses the real number x, the result encloses x as a complex number. The imaginary part is exactly 0. Called in line 255, by the generated kernel at the places named at `ball_to_complex_C`, and at `arith/backends.py:237`.

## `ball_add_RR` (lines 86-92)

This section is about all four forms of `ball_add`. The next three sections say only what differs.

**Assumes.** The radii of a and b are in P. For conclusion 3, a encloses x and b encloses y. *Caller: the operands (generated kernel, `arith/balls.py:526-564`). In lines 207 and 209 the operands are the constant 1 and a product. For its sums the generated kernel (`:591`, `:683`) adds to a ball that starts as (0, 0, 0), and then adds the results of the 32 threads of a group; `ball_shuffle` only moves them.*

**Concludes.** One output, the ball (h', l', r').
1. r' is in P. If r' is finite, both radii and all high words that enter r' are finite.
2. Suppose: if h_a is finite, then l_a is finite and |l_a| ≤ 2u|h_a|; and the same for b. If h' is finite, then all words are finite, |l'| ≤ u|h'| and |h' + l' − (h_a + l_a + h_b + l_b)| ≤ 4u²(|h_a| + |h_b|). This holds whatever the radii are.
3. The result encloses x + y.
4. If h' is not finite, l' is not finite.

**Computes.** x + y.
- (h', l') = the sum of the two pairs by `pair_sum`
- r' = RU(RU(|h_a| + |h_b|)·2^-104 + RU(r_a + r_b))

**Why.** *1* is (F4). *2* and *4* are `pair_sum`; the low words are ≤ 2^972.

*3.* Let r' be finite. Then r_a, r_b, h_a, h_b are finite, and by (a) so are l_a, l_b. If h' is not finite, neither is l' (by 4), and nothing is claimed about words or number, except (c) with D' = 0. Let h' be finite. |l_a| ≤ 2u|h_a| by (B1), so 2 applies: l' is finite and |l'| ≤ u|h'|. And
 |x + y − h' − l'| ≤ D_a + D_b + 4u²(|h_a| + |h_b|) ≤ r', since 4u² = 2^-104 and D_a ≤ r_a, D_b ≤ r_b. ∎

**Used by.** Lines 207, 209; the generated kernel (`arith/balls.py:22`, `:591`, `:683`).

**Open.** Nothing.

## `ball_add_CC` (lines 94-101)

**Assumes.** As `ball_add_RR`. *Callers: the generated kernel; line 463, where the operands are the target and the new term, see `accumulate_kernel`; `arith/kernels/short_products.cuh:280` in `tile_product`, where the operands are partial results of a product. That page must conclude that they enclose the partial sums.*

**Concludes.** One output, five numbers. The four conclusions of `ball_add_RR`, where 2 and 4 hold for each part, and 3 for complex x and y. For 3 it is enough that a and b enclose x and y in the weaker sense (top of this page). The result encloses x + y in the full sense.

**Computes.** `pair_sum` for each part; r' = RU(RU(m_a + m_b)·2^-104 + RU(r_a + r_b)) with m = `mag_C`.

**Why.** Only 3 needs a word. Let r' be finite. Then both radii and all high words of a and b are finite. So by the weaker sense all low words are finite and at most 2u times the high words, D_a ≤ r_a and D_b ≤ r_b. Nothing else about a and b is used. A part with h'_c not finite has l'_c not finite, and nothing is claimed for it. In the other parts |l'_c| ≤ u|h'_c|, and the rounding error E_c is ≤ 4u²(|a_c| + |b_c|), where a_c, b_c are the high words. By the triangle inequality in the plane, over the parts with h'_c finite,
 D' ≤ D_a + D_b + Σ E_c ≤ r_a + r_b + 2^-104(m_a + m_b) ≤ r'. ∎

**Used by.** Line 463; `arith/kernels/short_products.cuh:280`; the generated kernel.

**Open.** Nothing.

## `ball_add_CR` (lines 104-110)

**Assumes.** As `ball_add_RR`, with a complex and b real. *Callers: the generated kernel, and `ball_add_RC`.*

**Concludes.** One output, five numbers. The words of the imaginary part are those of a. Conclusions 1 to 4 of `ball_add_RR` for the real part, and the whole result encloses x + y. **A finite r' says nothing about the imaginary high word of a**: it does not enter the radius.

**Computes.** `pair_sum` for the real part; the imaginary part is copied; r' = RU(RU(|h_a| + |h_b|)·2^-104 + RU(r_a + r_b)) with the *real* high word h_a.

**Why.** Let r' be finite. Then r_a, r_b, h_a, h_b, and so l_a, l_b, are finite. If h' is finite, its error E is ≤ 4u²(|h_a| + |h_b|), and |l'| ≤ u|h'|. The parts of the result with finite high word are among those of a. So D' ≤ D_a + D_b + E, hence r' − D' ≥ r_a − D_a and r' ≥ r_a. This gives (c). The copied part keeps (a) and (b) by (B3). If h' is not finite, l' is not finite, only the copied part counts, D' ≤ D_a, and the same argument holds. ∎

**Used by.** Line 112; the generated kernel, for example for a complex formula plus a real constant.

**Open.** Nothing.

## `ball_add_RC` (lines 112-112)

**Assumes, Concludes.** As `ball_add_CR`, with the two arguments exchanged. *Caller: the generated kernel.* **Computes.** y + x by `ball_add_CR`. **Why.** x + y = y + x. **Used by.** The generated kernel. **Open.** Nothing.

## `product_radius` (lines 118-123)

**Assumes.** m_a, r_a, m_b, r_b are in P. c is a finite number > 0. *Caller: lines 131, 143, 160. The first and third argument are `mag_R` or `mag_C`, which are in P for all words. The radii are in P because the operands of `ball_mul` enclose something. c is the constant 2^-103 or 2^-102.*

**Concludes.** One output, ρ, in P. If ρ is finite, all four arguments are finite, and there are numbers A ≥ (1+2u)m_a and B ≥ (1+2u)m_b with
 ρ ≥ c·m_a·m_b + A·r_b + B·r_a + r_a·r_b + 2^-1000.

**Computes.** A bound for |xy − computed midpoint|. With A = `mid_bound`(m_a), B = `mid_bound`(m_b):
 ρ = RU(A·RU(B·c + r_b) + RU(RU(B + r_b)·r_a + 2^-1000)).
c·m_a·m_b is for the rounding of the midpoint, 2^-1000 for losses near 0, and the other terms for the radii.

**Why.** (F4) and the contract of `mid_bound`: ρ ≥ A·B·c + A·r_b + (B + r_b)·r_a + 2^-1000, and A·B ≥ m_a·m_b. ∎
*Example that satisfies all assumptions:* m_a = m_b = 1, r_a = r_b = 0, c = 2^-103; ρ is finite and slightly above 2^-103.

**Used by.** Lines 131, 143, 160.

**Open.** Nothing.

## `ball_mul_RR` (lines 125-133)

**Assumes.** The radii of a and b are in P. For conclusion 3, a encloses x and b encloses y. *Caller: the operands (generated kernel). In lines 207 and 209 the operands are the input of `ball_inv` and a number of radius 0.*

**Concludes.** One output, the ball (h', l', r').
1. r' is in P. If r' is finite, both radii and both high words are finite.
2. Suppose: if h_a is finite, then l_a is finite and |l_a| ≤ 2u|h_a|; and the same for b. If h' is finite, then all words are finite, |l'| ≤ u|h'| and |h' + l' − (h_a+l_a)(h_b+l_b)| ≤ 13u²|h_a·h_b| + 2η. This holds whatever the radii are.
3. The result encloses xy.
4. If h' is not finite, l' is not finite.

**Computes.** xy.
- (p, e) = the product of the pairs by `pair_prod`
- h' + l' = p + e without error (`sum_exact_ordered`)
- r' = `product_radius`(|h_a|, r_a, |h_b|, r_b, 2^-103)

**Why.** *1* is `product_radius`. *4* is `sum_exact_ordered`, 2.

*2.* If h' is finite, p and e are finite. By `pair_prod` all words are finite, and |e| ≤ |p| or p = e = 0. So the order that `sum_exact_ordered` needs is there: h' + l' = p + e and |l'| ≤ u|h'|. The error is that of `pair_prod` with α = β = 2, at most (12+3u)u²Q + 2η.

*3.* Let r' be finite. By 1 and (a) all words are finite, and by (B1) the low words are ≤ 2u times the high words. If h' is not finite, nothing is claimed. Let h' be finite. By 2, |l'| ≤ u|h'|. By `pair_prod`, 3, the error of the midpoint is ≤ (6+3u)u²m_a·m_b + 4u·e_a·m_b + 2u·e_b·m_a + 2η. With (B5),
 |xy − h' − l'| ≤ [A·r_b + B·r_a + r_a·r_b] + (6+3u)u²m_a·m_b + 2η ≤ r',
because 2^-103 = 8u² and 2η < 2^-1000. ∎

**Used by.** Lines 207, 209; the generated kernel (`arith/balls.py:23`).

**Open.** Nothing.

## `ball_mul_CR` (lines 135-145)

**Assumes.** As `ball_mul_RR`, with a complex and b real. *Callers: the generated kernel; line 459, see `accumulate_kernel`; `ball_mul_RC`.*

**Concludes.** One output, five numbers. As `ball_mul_RR`: 1 with all high words, 3 for complex x and real y, 4 for each part. (2 is not needed by a caller.)
*Not claimed:* that |l| ≤ 2u|h| is enough for the words of a. If |l_b| ≤ u|h_b|, this is true for the midpoint; a proof by hand stands on the page `arith/balls.md`, section `accumulate`. No caller needs it: in the generated kernels the operands enclose in the full sense (`arith/balls.md`, `evaluate`), and for line 459 see item 1 of `accumulate_kernel`.

**Computes.** Each part of a times b, by `pair_prod` and `sum_exact_ordered`; r' = `product_radius`(m_a, r_a, |h_b|, r_b, 2^-103) with m_a = `mag_C`(a).

**Why.** As for `ball_mul_RR`. Let r' be finite; then all words are finite. For each part with h'_c finite, |l'_c| ≤ u|h'_c|. Adding the errors of the two parts gives at most (6+3u)u²m_a·m_b + 4u·e_a·m_b + 2u·e_b·m_a + 4η, now with m_a = Σ|h_c| and e_a the sum of the two excesses. So by (B5) D' ≤ r'. ∎

**Used by.** Lines 147, 459; the generated kernel.

**Open.** Nothing.

## `ball_mul_RC` (lines 147-147)

**Assumes, Concludes.** As `ball_mul_CR`, with the two arguments exchanged. *Caller: the generated kernel.* **Computes.** yx by `ball_mul_CR`. **Why.** xy = yx. **Used by.** The generated kernel. **Open.** Nothing.

## `ball_mul_CC` (lines 150-162)

**Assumes.** As `ball_mul_RR`, both complex. *Callers: the generated kernel; line 457, see `accumulate_kernel`.*

**Concludes.** One output, five numbers. As `ball_mul_CR`.

**Computes.** The real part h_a·h_b − h_a2·h_b2 and the imaginary part h_a·h_b2 + h_a2·h_b (with low words): each is made from two results (p, e), (q, f) of `pair_prod`, joined by `pair_sum`. The sign − is exact. r' = `product_radius`(m_a, r_a, m_b, r_b, 2^-102).

**Why.** *Radius:* `product_radius`. Let r' be finite; then all words are finite and the low words are ≤ 2u times the high words. Take one part with h' finite. By `pair_sum`, 1, p, e, q, f are finite. (It may be used: |e|, |f| ≤ 2^1000 by `pair_prod`, 5.) So |l'| ≤ u|h'|. Let Q = Q₁ + Q₂ for the two products of this part, and let Z be the sum of the four terms (excess of one low word) × (high word of the other factor) in this part. Then
- the two products have together an error ≤ (6+3u)u²Q + 4uZ + 4η (`pair_prod`, 3);
- |e| + |f| ≤ (1+u)²(3uQ + Z) + 6η (`pair_prod`, 4), and |p| + |q| ≤ (1+u)Q + η by (F1);
- `pair_sum`, 1, adds at most (2+u)u(|e|+|f|) + u²(|p|+|q|).

The sum is at most [6 + 3u + 3(2+u)(1+u)² + 1 + u]u²Q + [4 + (2+u)(1+u)²]uZ + 5η ≤ (13+20u)u²Q + 7uZ + 5η. Add both parts. Every product of a high word of a with one of b occurs once, so ΣQ = m_a·m_b and ΣZ = e_a·m_b + e_b·m_a. The whole error of the midpoint is ≤ (13+20u)u²m_a·m_b + 7u(e_a·m_b + e_b·m_a) + 10η. As 2^-102 = 16u², (B5) gives D' ≤ r'. A part with h' not finite has l' not finite (`pair_sum`, 3), and nothing is claimed. ∎

**Used by.** Line 457; the generated kernel.

**Open.** Nothing.

## `scaled_low_part` (lines 168-175)

**Assumes.** f = ±2^j is a finite double. h' is the new high word. *Caller: `ball_scale2`, lines 181, 190, 192.* The function reads the global switch `KEEP_LOW_PARTS`, which is fixed when the kernel is compiled (`arith/balls.py:51-53`, set by `configure`, `:45-48`). Both settings are covered. It is on for `defect/defect.py:497-502`, `bounds/cell_polynomials.py:274-279`, `adjoint/adjoint_stage.py:27`, and where `arith/backends.py:180` asks for it; otherwise it is off.

**Concludes.** One output l'. Let h' = RN(hf), with the words h, l before the scaling; if h is finite, let l be finite with |l| ≤ 2u|h|.
1. If h' is finite, then h, l and l' are finite. Either l' = RN(lf), and then |l' − lf| ≤ η/2; or l' = 0, |h'| < 2^-969 and |lf| < 2^-1020.
2. If h' is not finite, then l' = RN(lf), with both settings of the switch and for every l. This includes a finite h whose product hf overflows.

**Computes.** The low word l·f. With the switch on: RN(lf). With the switch off: 0 if |h'| < 2^-969, otherwise RN(lf).

**Why.** *1.* If h' is finite, so is h by (R5), and then l by assumption. |lf| ≤ 2u|hf| ≤ 2u(|h'|(1+2u) + η), so it is far below Ω, and RN(lf) is finite with error ≤ η/2 by (F3). In the case of 0, |hf| ≤ 2^-969 + η/2, so |lf| ≤ 2u·2^-969 + uη < 2^-1020. *2.* The comparison |h'| < 2^-969 is false for ±∞ and for NaN. ∎

**Used by.** Lines 181, 190, 192.

**Open.** Nothing.

## `ball_scale2_R` (lines 177-184)

This section is about both forms, real and complex.

**Assumes.**
- f = ±2^j is a finite double, not 0. No other range of j is needed. *Test:* `arith/balls.py:407-408` for the generated kernel: the constant is a power of two between 2^-200 and 2^200, so it is a double without rounding. *For line 461:* `arith/balls.py:1172-1174`; kind 3 is chosen only if the stored factor has no error and its mantissa is ±1/2.
- a encloses x. *Caller: the operand (generated kernel); in line 461 see `accumulate_kernel`.*

**Concludes.** One output, the ball (h', l', r').
1. r' is in P. If r' is finite, r is finite.
2. The result encloses fx, with both settings of `KEEP_LOW_PARTS`.
3. If r' and h' are finite, h and l are finite. **But h' can be ±∞ with l' finite and r' finite** although h was finite. Then only clause (b) is claimed.

**Computes.** fx. h' = RN(hf); l' = `scaled_low_part`; r' = RU(r·|f| + 2^-1000).

**Why.** *1* is (F4). By symmetry let f > 0. Let r' be finite; then r is finite and r' ≥ fr + 2^-1000.

*Infinite h'.* Let h'_c = +∞ and l'_c finite. If h_c = +∞: l'_c finite means l_c finite, so x_c ≥ −r and fx_c ≥ −fr ≥ −r'. If h_c is finite, h_c > 0, so h_c + l_c ≥ 0 by (B1), and x_c ≥ h_c + l_c − D ≥ −r; again fx_c ≥ −r'. The case −∞ is symmetric. If h'_c is NaN, nothing is claimed.

*Distance.* Take the parts with h'_c finite; there h_c is finite. The loss of h'_c is ≤ η/2 (F3), that of l'_c is < 2^-1020. For both parts together the loss is below 2^-1019. So D' ≤ fD + 2^-1019 ≤ r', and
 (*) r' − D' ≥ f(r − D) + 2^-1000 − 2^-1019, and r' ≥ 2^-1000 = 2^74·η.

*The low word is small.* Take one part with h' finite, without index. If l' = 0 there is nothing to show. So l' = RN(lf) ≠ 0 and |lf| > η/2 by (R4). We show |l'| ≤ u|h'|, or that the second case of (a) holds for some w'.

Case 1: lf is a multiple of η, or |lf| ≥ 2^-1022. Then l' = lf by (F3), |l'| ≥ η, and |hf| > |lf|/(2u) ≥ 2^-1022 by (B1). So h' = hf, too.
- If |l| ≤ u|h|, then |l'| ≤ u|h'|.
- Otherwise a has the second case with some w. If wf ≥ η, take w' = wf. The conditions on h and l are multiplied by f. If r ≥ 2^74·w, then r' ≥ 2^74·w'. If r ≥ D + 2w, then r' ≥ D' + 2w' by (*).
- If wf < η, take w' = η. h' and l' are multiples of η. u|h'| > |l'|/2 ≥ η/2 by (B1). |l'| < u|h'| + wf < u|h'| + η. And r' ≥ 2^74·η by (*).

Case 2: lf is not a multiple of η, and |lf| < 2^-1022. Then |l'| = kη with an integer k ≥ 1 and k ≤ |lf|/η + 1/2. We take w' = η and show
 (**) u|hf| > η/2 and u|hf| > (k−1)η.
This is enough: u|hf| > η/2 means |hf| > 2^-1022, so h' = hf by (F3); then |l'| < u|h'| + η, and r' ≥ 2^74·η.
- If |l| ≤ u|h|: u|hf| ≥ |lf| > η/2, and u|hf| ≥ |lf| ≥ (k − 1/2)η.
- Otherwise |l| = nw with an integer n ≥ 1. Since lf is not a multiple of η, neither is wf. So wf = 2^-i·η with an integer i ≥ 1. From |l| < u|h| + w we get u|hf| > (n−1)·2^-i·η.
 If k = 1: |lf| > η/2 means n > 2^(i−1), so n − 1 ≥ 2^(i−1), and u|hf| > η/2. This is also > (k−1)η = 0.
 If k ≥ 2: n·2^-i ≥ k − 1/2, so (n−1)·2^-i ≥ k − 1/2 − 2^-i ≥ k − 1. Hence u|hf| > (k−1)η ≥ η. ∎

**Used by.** The generated kernel for a product with a power of two (`arith/balls.py:409`).

**Open.** Nothing.

## `ball_scale2_C` (lines 186-195)

**Assumes, Concludes.** As `ball_scale2_R`, for complex a and x and real f. *Callers: the generated kernel (`arith/balls.py:409`) and line 461.* **Computes.** The same steps for each part, and the same radius. **Why.** The proof above is written for both forms; the case distinction is made for each part, with the common r and D. **Used by.** Line 461; the generated kernel. **Open.** Nothing.

## `ball_inv` (lines 201-212)

**Assumes.** The real ball a = (h, l, r) encloses x. *Caller: the operand (generated kernel, `arith/balls.py:28`). `Ball.inv` at `:364-366` refuses complex balls.*

**Concludes.** One output, the ball (q₁, q₂, r'). There is no test and no report.
1. r' is in P, and the result encloses 1/x.
2. If r' is finite, then x ≠ 0, and **both words q₁, q₂ are finite**, with |q₂| ≤ u|q₁|. This is an exception to point 1 at the top of the page.

3. If x = 0, then r' = +∞. If h, l, r are finite and r ≥ (1/2 + 2⁻⁵⁰)·|h + l|, that is, the relative error of a is about 1/2 or more, then r' = +∞.

**Computes.** An enclosure of 1/x by one step of Newton's method.
- q₀ = RN(1/h), and d = the high word of the ball 1 − (h, l, 0)·(q₀, 0, 0)
- q₁ + q₂ = q₀ + RN(q₀·d) without error (`sum_exact_ordered`)
- E = `ball_bound_R` of the ball 1 − a·(q₁, q₂, 0), a bound of |1 − x(q₁+q₂)|
- r' = RU(RU(2M)·E) with M = `mid_bound`(|q₁|), if E < 1/2; otherwise r' = +∞

**Why.** The proof uses only the contracts above. For the division: RN(1/h) for finite h ≠ 0, and ±∞ for h = 0. *Specification: IEEE 754, CUDA.*

*r' is in P:* E, M and 2 are in P, and (F4). A NaN in E makes the comparison false, so then r' = +∞.

Let r' be finite. Then E < 1/2, so E is finite.

*Step 1, all numbers are finite.* The radii that enter E are in P, so conclusions 1 of `ball_bound_R`, `ball_add_RR` and `ball_mul_RR` apply; `ball_neg_R` keeps radii. (These conclusions do not need that q₁, q₂ are good.) So h, r and q₁ are finite, and l is finite by (a). q₁ is the rounded sum q₀ + RN(q₀·d), so q₀ and d are finite by (R5). Therefore h ≠ 0.

*Step 2, d is tiny.* If |1/h| ≥ 2^-1022, then |hq₀ − 1| ≤ u by (F1). Otherwise |h| > 2^1022, and |hq₀ − 1| ≤ |h|·η/2 < 2^1024·2^-1075 = 2^-51. Since d is finite, conclusion 2 of `ball_add_RR` says that the product (H, L) of (h, l) and (q₀, 0) has finite words. By (B1) |l| ≤ 2u|h|, so conclusion 2 of `ball_mul_RR` applies: |H + L − (h+l)q₀| ≤ 13u²|hq₀| + 2η ≤ 14u². Also |l·q₀| ≤ 2u|hq₀| ≤ 2^-52(1 + 2^-51). So |1 − H − L| ≤ 2^-51 + 2^-52 + 2^-100. The sum 1 − (H, L) adds an error ≤ 4u²(1 + |H|) ≤ 2^-102, and its high word d is at most (1+2u) times the modulus of the pair. Hence |d| < 2^-50.

*Step 3, the ordered sum.* |q₀·d| < |q₀|, and rounding keeps order, so |RN(q₀·d)| ≤ |q₀|. This is what `sum_exact_ordered` assumes. As q₁ is finite, q₂ is finite, q₁ + q₂ = q₀ + RN(q₀·d) and |q₂| ≤ u|q₁|. Put q = q₁ + q₂. The ball (q₁, q₂, 0) encloses q.

*Step 4, the test.* By the contracts, a·(q₁, q₂, 0) encloses xq, then 1 − a·(q₁, q₂, 0) encloses 1 − xq, and |1 − xq| ≤ E < 1/2.

*Step 5, the error.* So xq > 1/2. Hence x ≠ 0 and 1/|x| < 2|q|. Therefore
 |1/x − q| = |1 − xq|/|x| ≤ 2|q|E ≤ 2ME ≤ r',
because M ≥ (1+2u)|q₁| ≥ |q|. The words are finite and |q₂| ≤ u|q₁|, so (q₁, q₂, r') encloses 1/x. ∎

*Point 3.* A test E < 1/2 that passes makes E finite, so steps 1 and 3 apply without r' being finite, and |1 − zq| ≤ E for every z that a encloses. For x = 0 this gives 1 ≤ E, so the test fails and r' = +∞. Let now m = h + l and r ≥ (1/2 + 2⁻⁵⁰)|m|. Then a encloses m + |m|/2 and m − |m|/2: the distance |m|/2 is at most r − 2⁻⁵⁰|m|, and a power of two w of clause (a) satisfies 2w ≤ 4u|h| ≤ 2⁻⁵⁰|m|. If the test passed, both numbers would give |1 − mq| + |mq|/2 ≤ E < 1/2; but |mq| ≥ 1 − |1 − mq|, so the left side is at least 1/2. So r' = +∞.

If the first proposal q₀ or d were wrong, only step 3 would suffer; the test in step 4 decides everything else.

**Used by.** The generated kernel, for `Ball.inv` and for divisions by a ball (`arith/balls.py:174, 179, 420, 425`): `orbit/box.py:165, 573, 623, 979, 1140`, `orbit/suprema.py:137`, `orbit/torus.py:203`, `orbit/defect_program.py:79, 80`, `adjoint/norms.py:83`, `adjoint/second_model.py:74`, `adjoint/adjoint_defect.py:279`.

**Open.** Nothing.

## `ball_widen` (lines 218-222)

For real and for complex balls. This function enlarges the radius of a stored result by a bound that has the form of a matrix of rank two.

**Assumes.** Let r₁, c₁, r₂, c₂ be the high words of the four other arguments. Their low words and radii are not read. *The only callers are the three formulas at `arith/balls.py:841, 884, 887`; the source of each item is given for them.*
1. r₁, c₁, r₂, c₂ are in P. *Caller: they are the fields of `error_bound` (`arith/residue_product.py:533-546`), sums and products of norms, times positive constants. That page must conclude that the norms are in P.*
2. The radius r of a is in P. *Caller: in the call at `arith/balls.py:841` the ball a is made without a radius, so r = 0. At `arith/balls.py:884` it is a modulus times a positive constant. At `arith/balls.py:887`, a is the result of the inner `ball_widen`; conclusion 1.*
3. If a high word h_c of a is finite, then l_c is finite and |l_c| ≤ u|h_c|. *Caller: h and l come from `product_of_integers`, which joins each pair without error. The page of `arith/residue_product.py` must conclude it.*
4. For the number X: if all numbers here are finite, |X − midpoint of a| ≤ r₁c₁ + r₂c₂ + 2^-105·Σ|h_c| + r. *Caller: this is the error bound of the integer product. The page of `arith/residue_product.py` and the sections `ball_product` and `ball_product_sharp` must conclude it.*

**Concludes.** One output: the ball with the words of a and a new radius r'.
1. r' is in P. If r' is finite, all numbers above are finite, and r' ≥ r₁c₁ + r₂c₂ + 2^-105·Σ|h_c| + r. This needs only assumptions 1 and 2.
2. With 3 and 4 the result encloses X.

At `arith/balls.py:884` the ball a is not yet an enclosure; there only conclusion 1 is used.

**Computes.** r' = RU(r₁·c₁ + RU(r₂·c₂ + RU(m·2^-105 + r))) with m = `mag`(a).

**Why.** *1* is (F4). *2.* If r' is finite, all words are finite by 1 and 3, the low words are small, and D' = |X − midpoint| ≤ r' by 4 and 1. ∎
*Example that satisfies all assumptions:* a = (1, 0, 0), r₁ = c₁ = r₂ = c₂ = 0, X = 1. Then r' = 2^-105.

**Used by.** `arith/balls.py:841, 884, 887`, as text in the generated kernel.

**Open.** Nothing.

## `load_rball` (lines 228-235)

Exact: reads (h, l, r) from place `at` of three arrays. If the array of low words or of radii is missing (address 0), the value is 0. So a missing radius array means "the stored numbers are exact". Assumption: `at` lies in the arrays. *Caller:* the generated kernel computes places from the shape and the strides of a stored matrix (`arith/balls.py:547`, `:650-652`), and `Ball.leaf` (`:256-266`) tests that all parts have one layout; line 255 gets its places from the kernels below. Called at `arith/balls.py:544` and line 255.

## `load_cball` (lines 237-251)

Exact: reads a complex ball. Real and imaginary words stand at places 2·at and 2·at + 1, the radius at place at. Missing low words or radii are 0, as above. Same assumption. Called in lines 255 and 463 and at `arith/balls.py:544`.

## `load_as_complex` (lines 253-256)

Exact: `load_cball` if the flag is set; otherwise `load_rball`, turned into a complex ball with imaginary part 0. So the kernels below have one text for real and complex matrices. Called in lines 304, 350, 407, 453. The flag there is a constant of the compiled kernel, chosen from the type of the matrix: `arith/balls.py:775`, `:922-927`, `:947`.

## `store_ball_R` (lines 258-263)

Exact: writes the three numbers to place `at` of three arrays, and nothing else. Assumption: `at` lies in the arrays, and no other thread writes there. *Caller:* each thread of the generated kernel stores at its own number (`arith/balls.py:588`); for the kernels below see there. Called in lines 331, 387, at `arith/balls.py:588` and at `arith/kernels/short_products.cuh:307`.

## `store_ball_C` (lines 265-272)

Exact: writes the words to places 2·at, 2·at + 1 of two arrays and the radius to place at of a third. Same assumption. Called in lines 326, 382, 463, at `arith/balls.py:588` and at `arith/kernels/short_products.cuh:305`.

## `band_kernel` (lines 281-334)

**Notation.** A *table* holds, for each of `NTAB` tables t, each node i (there are `ncol`) and each k = 0 … n−1 (n = `KLEN`), a pair (th, tl) for an exact number T_tk(i). It stands for a band matrix: row i has the entries T_tk(i) in the columns first(i) + k. The coefficient balls form a matrix with one index p along the band and one index j (there are `n_cols`), stored at place p·sk + j·sj.

**Assumes.**
1. 1 ≤ n ≤ 4095. *Test:* `arith/balls.py:772` (`depth`, an integer).
2. first(i) ≥ 0, and first(i) + n is at most the number of coefficients along the band. *Test:* `arith/balls.py:772` compares `stop` with this number. By the constructor `BandTable`, `stop` = max first + n, and first ≥ 0 is tested (`:739-742`). Two tables skip the constructor, `orbit/cell_grid.py:186, 199`. There first = 0 and `stop` = n (`:189, 194, 204, 205`). The sum first(i) + k is formed with 32 bits, so the number of coefficients along the band must be below 2^31. *Caller:* it is the dimension of a space of splines in one variable; for `bounds/cell_polynomials.py:180, 183` it is counted on the page `bounds/traced_modes.md`, section `TileGrid.coefficient_block`: at most 72 or 5000 cells with at most 36 functions each, and a few more. For the tables of `orbit/cell_grid.py` (`orbit/defect_program.py:388, 391`) first is 0 and n < 4096, so every sum is below 4096.
3. Each th is finite, |tl| ≤ 2u|th|, and |tl| ≤ u|th| + e* with e* = 0 or e* = η/2. *Test:* `Ball.from_data` (`arith/balls.py:280`) through the constructor (`:734`), and `ball_on_card` (`orbit/cell_grid.py:38`) for the other two tables. A pass means |tl| ≤ RN(u|th|). If u|th| ∈ G, in particular for |th| ≥ 2^-969, this is |tl| ≤ u|th|. Otherwise RN(u|th|) ≤ u|th| + η/2. And RN(u|th|) ≤ 2u|th| always: it is 0 for u|th| ≤ η/2, and above that η/2 < u|th|. So one can take e* = 0 if no entry has |tl| > u|th|, and e* = η/2 otherwise.
4. |T − th − tl| ≤ κ|th| + η₀ for all entries of the table, with 0 ≤ κ < 2^-60 and some η₀ ≥ 0. *κ: test* `arith/balls.py:773`. *The inequality: the makers of the tables,* `band_table` (`bounds/arb_tables.py:30-40`; parts of it are taken at `bounds/traced_modes.py:354`) and `orbit/cell_grid.py:180-205`. Their pages must conclude it for the η₀ of item 7.
5. `c_rel` ≥ (1+u)^(n+2)·X_n·u² + (1+2u)κ, with X_n = 9 + 4n + n(n+1)/2. *Caller:* `arith/balls.py:781`, shown below under Why.
6. `c_rad` = 1 + 4u. *Caller:* `arith/balls.py:786`; 2^-51 = 4u, and the sum is a double.
7. `eta` is in P, and if it is finite, `eta` ≥ (1+2u)η₀ + e*. (−∞ is excluded: with it the radius would be −∞ as soon as one coefficient is not 0.) *In P:* the constructor tests 0 ≤ η < 10^100 (`arith/balls.py:740`), and NaN fails this test. The other two tables skip the constructor; there η is a maximum with 0, times a positive number (`orbit/cell_grid.py:192-193`), so it is ≥ 0 or +∞, and the part of a table takes the same η (`:204`). `band_apply` multiplies the stored η by 1 + 2^-50 (`arith/balls.py:787`), which keeps it in P. *Large enough:* this depends on how η was made. *So the makers of the tables must conclude it,* `bounds/arb_tables.py:39` and `orbit/cell_grid.py:192-193`.
8. The coefficient balls enclose numbers x_pj. *Caller: `band_apply` gets them at `bounds/cell_polynomials.py:180, 183` and `orbit/defect_program.py:388, 391`; the pages of these functions must conclude it.*
9. The three output arrays have `NTAB`·`ncol`·`n_cols` places each. They do not overlap each other, nor the table, nor the coefficients, nor the list `first`. *Caller:* three new arrays, made at `arith/balls.py:777-779`; `first` is an array of whole numbers of its own (`:736`, `orbit/cell_grid.py:189`). The number of threads is at least `ncol`·`n_cols` (`arith/balls.py:758-760`).
10. The words th and tl for (t, k, i) lie at place (t·n + k)·`ncol` + i of two arrays, without gaps, and both arrays exist. *Caller, for the constructor:* `Ball.from_data` stores each array without gaps (`arith/balls.py:270-273`), and the constructor tests that there are low words (`:740`). *For the other two tables:* `ball_on_card` stacks high words, low words and radii to one array without gaps (`orbit/cell_grid.py:42, 188`), and the part of a table is copied without gaps (`:200, 201`). The number t·n + k is formed with 32 bits. This is enough, because n ≤ 4095 and `NTAB` is the number of derivatives in the table, a few.

**Concludes.** Outputs: the three output arrays, and nothing else. Every place is written exactly once. For table t, node i and index j let (z, r) be the ball at place t·`ncol`·`n_cols` + q, where q = i·`n_cols` + j, or q = j·`ncol` + i if `rows_fast` is set.
- r is in P, and the ball encloses Z = Σ_k T_tk(i)·x_(first(i)+k, j).
- If r is finite, then each finite high word h has |l| ≤ u|h|; and if h is not finite, l is not finite.

Real and complex coefficients (`CX`) and both orders of the output are covered.

**Computes.** Z, for all tables at once.
- For each part: the loop of `pair_fma_unnormalised` over k, then one `sum_exact`.
- With m_k, r_k = `mag` and radius of the k-th coefficient, all rounded upwards: M = Σ|th_k|·m_k, R = Σ|th_k|·r_k, N = Σ(m_k + r_k).
- r = RU(M·`c_rel` + RU(R·`c_rad` + RU(N·`eta` + 2^-1000))).

**Why.**

*Each place once.* The threads have the numbers q = 0, 1, 2, …; those with q ≥ `ncol`·`n_cols` stop. For the others q determines (i, j) by division with remainder, and every pair (i, j) occurs once. Thread q writes the places t·`ncol`·`n_cols` + q for t < `NTAB`. These are different for different (t, q).

*Radius in P:* (F4), because `eta` is in P by 7. Let r be finite. Then M, R, N and `eta` are finite, so all m_k, r_k and all words of the coefficients are finite. (If N = 0 and `eta` is infinite, the product is NaN, and r is not finite.) By 7, `eta` ≥ (1+2u)η₀ + e*.

*A part with h not finite* has l not finite (`sum_exact`). Nothing is claimed for it. Let h be finite. Then |l| ≤ u|h| by the contract of `pair_fma_unnormalised`. Its assumptions hold: |tl| ≤ 2u|th| by 3, and (B1) for the coefficients.

*Distance.* Write x_k for the coefficient, x°_k for its midpoint, D_k ≤ r_k for the distance, s_k = r_k − D_k, and e_k for the excess of its low words. Then
 T_k·x_k − (th_k+tl_k)x°_k = (T_k − th_k − tl_k)·x_k + (th_k+tl_k)(x_k − x°_k).
By 4, (B4) and 3 its modulus is at most
 (κ|th_k| + η₀)((1+2u)m_k + r_k) + ((1+u)|th_k| + e*)·D_k.
The rounding error of both parts together is, by `pair_fma_unnormalised` with n steps for each part and with 4101 ≥ (n+5)(1+u)^(n+2), at most
 (1+u)^(n+2)·X_n·u²·Σ|th_k|m_k + 4101u·Σ(e*·m_k + e_k·|th_k|) + 2^-1059.
Sort the terms.
- With |th_k|m_k: the factor is (1+u)^(n+2)X_n·u² + (1+2u)κ ≤ `c_rel`.
- With |th_k| alone: κr_k + (1+u)(r_k − s_k) + 4101u·e_k. By (B2) e_k ≤ 2^-73·r_k + s_k, and 4101u·2^-73 < u². So this is ≤ (1 + u + κ + u²)r_k ≤ (1+4u)r_k.
- Without |th_k|: η₀((1+2u)m_k + r_k) + e*·D_k + 4101u·e*·m_k ≤ [(1+2u)η₀ + e*]·(m_k + r_k) ≤ `eta`·(m_k + r_k).

Hence D' ≤ `c_rel`·M + `c_rad`·R + `eta`·N + 2^-1059 ≤ r. ∎

*Why the caller's constant is large enough (item 5).* The caller computes ((X_n·2^-106) + κ)·(1 + 2^-39) in doubles. X_n is a whole number below 2^24, so the first product has no error; the sum and the last product round once each. So the result is ≥ (X_n·u² + κ)(1−u)²(1 + 2^-39), and (1−u)²(1+2^-39) ≥ 1 + 2^-39 − 2^-51. On the other side (1+u)^(n+2) ≤ (1+u)^4097 ≤ 1/(1 − 4097u) < 1 + 2^-40, and 1 + 2u < 1 + 2^-40. As 2^-40 < 2^-39 − 2^-51, this is enough. ∎

*Example that satisfies all assumptions:* n = 1, one table, one node, one coefficient, T = 1 stored as (1, 0), first = 0, κ = η₀ = e* = `eta` = 0, `c_rel` = 2^-102 (X_1 = 14), `c_rad` = 1 + 4u, coefficient (1, 0, 0), x = 1. The output is (1, 0, r) with r slightly above 2^-102, and Z = 1.

**Used by.** `band_apply`, `arith/balls.py:767-790` (kernel text `:749-764`).

**Open.** Nothing.

## `short_product_columns` (lines 394-411)

This is the body of the two kernels that follow. It contains `short_product_step` (343-364), the work for one k, and `short_product_store` (368-390), the end.

**Notation.** One product A·B, or A\*·B if `conj_a` is set and A is complex. The entry in row i and column j is Z_ij = Σ_k a_ik·b_kj, k = 0 … K−1, K = `KLEN`. In the case A\*·B, a_ik is the conjugate of the stored entry (k, i); the strides `a_rs`, `a_ks` are then exchanged by the caller. The ball of a_ik is read at place `a_base` + i·`a_rs` + k·`a_ks`, that of b_kj at `b_off` + k·`b_ks` + j·`b_cs`.

**Assumes.**
1. K ≤ 2047. *Test:* `arith/balls.py:1034` for the single product, `:1057` for the batch.
2. `c_rel` ≥ (1+u)^(n+2)·X_n·u², with n = 2K if both factors are complex, and n = K otherwise. *Caller:* `_short_constant` (`arith/balls.py:895-897`), called with this n at `:1037` and with n = 2K at `:1065`. In doubles it is X_n·2^-106·(1+2^-39) with one rounding; the computation at the end of `band_kernel` with κ = 0 shows that this is enough, since n + 2 ≤ 4096.
3. The balls read enclose the entries a_ik (before the conjugation) and b_kj of two matrices. *Caller: `short_product` and `short_product_batch` in `arith/balls.py`; that page must carry it on.* A test of the low words of A and B is not needed for this kernel: (a) contains what is used.
4. All places read lie in the arrays. *Test:* the inner dimensions agree (`arith/balls.py:1034, 1057`); shapes and strides belong to the same stored matrix (`:900-905`).
5. The three output arrays do not overlap each other, nor the input. *Caller:* three new arrays (`arith/balls.py:1023-1027`), made at `:1036, 1060`.

**Concludes.** Outputs: the places (`out_row0` + i)·`ncol` + j of the three output arrays, for the column j = 128·(block number in x) + thread number, if j < `ncol`, and the at most four rows i = 4·(block number in y) + 0 … 3 with i < `nrow`. Nothing else is written. For each of these:
- r is in P, and the ball encloses Z_ij.
- If r is finite, then each finite high word h has |l| ≤ u|h|. (Without "if r is finite" this would be false: a = (−1.5·2^971, (2^53 − 1)·2^971, +∞), b = (1, 0, 0). A ball with infinite radius may have any words.)
- **A finite radius shows that the left factor is finite.** If r is finite, then for every k < K all high words and the radius of the stored ball of a_ik are finite.
- **It shows nothing about the right factor.** A term with a_ik stored as exactly 0 (high words and radius 0) is skipped. Then an entry b_kj that is not finite can go unseen, and r is finite. For the enclosure this is harmless, because the term is 0·b_kj = 0.

All four combinations of real and complex factors (`CA`, `CB`) are covered.

**Computes.** Z_ij.
- For each part the loop of `pair_fma_unnormalised`. With two complex factors each part gets two products for each k; the sign − in the real part is exact.
- With m_a, r_a, m_b, r_b = `mag` and radius of a_ik and b_kj, all rounded upwards over the terms not skipped: M = Σ m_a·m_b and R = Σ [A·r_b + r_a·RU(B + r_b)], where A = `mid_bound`(m_a), B = `mid_bound`(m_b).
- At the end one `sum_exact` for each part. r = 0 if M = R = 0; otherwise r = RU(M·`c_rel` + RU(R + 2^-1000)).

**Why.** r is in P by (F4). Let r be finite.

*Skipped terms.* If all high words of a_ik are 0 and the radius is 0, then the low words are 0 by (B1), so a_ik = 0 by (c), and the term is exactly 0. We now sum only over the terms not skipped. X_n grows with n, so fewer steps do no harm.

*The left factor is finite.* As r is finite, M and R are finite. So by (F4) every number that went into them is finite, among them m_a and r_a of each term not skipped; and m_a is finite only if all high words of a_ik are. In a skipped term the high words and the radius are 0.

*Case M = R = 0.* By (F4) all numbers are finite, and in each term m_a·m_b = 0, A·r_b = 0 and r_a·(B + r_b) = 0 exactly. The product a_ik·b_kj is 0: if m_a = 0, then either r_a = 0 and a_ik = 0, or B + r_b = 0 and b_kj = 0. If m_a > 0, then m_b = 0 and, because A > 0, r_b = 0; so b_kj = 0. Hence Z_ij = 0. All products of high words are 0, so by `pair_fma_unnormalised`, 3, all words of the result are 0. The ball (0, 0, 0) encloses 0.

*Other case.* r ≥ `c_rel`·M + R + 2^-1000, and M, R are finite. So m_a, r_a, m_b, r_b are finite in every term, and with them all words. A part with h not finite has l not finite, and nothing is claimed for it. Let h be finite. Then |l| ≤ u|h|. For the distance, use (B5) for each term:
 Σ|a_ik·b_kj − a°·b°| ≤ R − 4100u·Σ(e_a·m_b + e_b·m_a).
The rounding error of both parts together: each product of a high word of a with one of b occurs once, so the sum of all Q is Σ m_a·m_b ≤ M, and the excess terms add up to Σ(e_a·m_b + e_b·m_a). As n ≤ 4094 and (n+5)(1+u)^(n+2) ≤ 4100, the error is at most
 (1+u)^(n+2)·X_n·u²·M + 4100u·Σ(e_a·m_b + e_b·m_a) + 2^-1059.
The sum of the two is ≤ `c_rel`·M + R + 2^-1059 ≤ r. ∎

*Example that satisfies all assumptions:* K = 1, both factors real, A = B = (1, 0, 0), `c_rel` = `_short_constant`(1) ≈ 14·2^-106. The result is (1, 0, r) with r slightly above `c_rel`.

**Used by.** Lines 420, 434.

**Open.** Nothing.

## `short_product_direct` (lines 416-422)

**Assumes.** Items 1 to 5 of `short_product_columns`, for one pair A, B of matrices with M = `nrow` rows of A and N = `ncol` columns of B. The grid has at least N/128 blocks in x and M/4 in y. *Caller:* `arith/balls.py:917`. *Test:* M < 262144 = 4·65536 (`:1034`), because the card allows at most 65535 blocks in y. If the card refuses the start, the call gives an error (`:1045`).

**Concludes.** Outputs: the three arrays of an M × N matrix of balls. Each place is written exactly once, and entry (i, j) encloses Z_ij, with the further conclusions of `short_product_columns`. In particular: if the radius of entry (i, j) is finite, then row i of A has only finite high words and radii. `mm` in `arith/backends.py` needs this for products with more than 2,000,000 columns, and through it `closing_factor` (`cells/band_closing.py:40-52`). Nothing follows for B.

**Computes.** `short_product_columns` with all offsets 0. **Why.** Each j < N is 128·x + thread for exactly one block number x and thread; each i < M lies in exactly one group of four. So the entries (i, j) are divided among the threads without overlap, and the place i·N + j determines (i, j). The rest is the contract of `short_product_columns`. ∎

**Used by.** `_direct_product`, `arith/balls.py:1030-1046` (text `:918`). It is reached for `summation` = "direct" (`orbit/box.py:230`), and for products with more than 2,000,000 columns (`arith/balls.py:1083-1084`).

**Open.** Nothing.

## `short_product_direct_batch` (lines 427-436)

**Assumes.** As `short_product_direct`, for each of `count` pairs A_z, B_z, both complex. *Test:* `arith/balls.py:1057-1059`, also `count` < 65536. *Caller:* the grid at `:933`; steps between the matrices at `:1062`.

**Concludes.** Outputs: the three arrays of `count` matrices M × N. Each place is written exactly once, and entry (z, i, j) encloses entry (i, j) of A_z·B_z or A_z\*·B_z, with the further conclusions of `short_product_columns`, also that row i of A_z is finite if the radius of entry (z, i, j) is.

**Computes.** For the block number z: `short_product_columns` with offsets z·`b_zs`, z·`a_zs` and output rows from z·M on. **Why.** Matrix z is written to the rows zM … zM + M − 1. For different z these are disjoint, because i < M. Inside one z the argument of `short_product_direct` holds. ∎

**Used by.** `_direct_batch`, `arith/balls.py:1049-1068` (text `:934`), only for `summation` = "direct". No call in the certified run was found that asks for it: all objects of `BallBackend` in `cells/` and `count/` are made with the default "two_pass".

**Open.** Nothing.

## `accumulate_kernel` (lines 445-464)

**Notation.** The target is a stored complex matrix of balls with row length `ld`. X is a stored matrix with mq rows and nq columns, real or complex (`CB`); X' is X, or its entrywise conjugate if `conj_b` is set. (For the adjoint the caller also exchanges the strides `s0`, `s1`.) Row i of X belongs to row ρ(i) of the target, column j to column γ(j). If a list is missing, ρ(i) = i or γ(j) = j.

**Assumes.**
1. X encloses a matrix, called X too, in the full sense. The target encloses a matrix T, at least in the weaker sense (top of this page). For the target this is asked place by place: the claim for one place needs it only for this place. *Caller of `accumulate` (`arith/balls.py:1156-1181`); all of them are in the list below.*
   - *Target.* At `cells/elimination.py:234` it is a pair with radius 0, and only |l| ≤ 2u|h| is known (`cells/elimination.md`, "Low words"; `form_below_ball` on the page `arith/front.md`). So the weaker sense is needed there. It is known only on and below the diagonal, but the kernel also writes to places above the diagonal inside the blocks of 3072 columns. For these places nothing is claimed, and it does no harm, because the claim holds for each place by itself. In all other calls the target starts as a matrix of zeros and encloses in the full sense.
   - *X.* In every call X is a result of `mm`, `hm` or `evaluate`, a part of such a result, or a matrix of the geometry or of the closing. All of these enclose in the full sense (`arith/backends.md`, "Words" and `BallBackend.mm`, "Low words"; `cells/cell_form.md`, "Small low words"). The four pairs with radius 0 in `cells/elimination.py` never come here as X (`cells/elimination.md`, "Low words"). So no caller needs a weaker assumption on X.
2. The numbers ρ(i) are different and lie in the target; the same for γ(j). *Test:* `arith/balls.py:1164` for the lengths, also of missing lists. `guard_indices` (`:1131-1146`), called at `:1168-1169`, tests range and repetition. It does so in one of two ways. If the list was made on the host with a summary, a failure stops the call before the kernel starts. Otherwise a failure sets bit 16 in the fault word, and *the kernel runs all the same*; the word is tested later by `raise_if_fault`, at `cells/block_leaves.py:377, 435`, `cells/block_zero.py:423, 476`, `cells/elimination.py:203, 249`. All kernels of `cells/` stand on one stream; the only other stream there copies finished matrices to the host (`cells/block_leaves.py:82-102, 277`). So this report cannot be lost. But it comes after the writing: a list that is out of range would already have changed memory outside the target. So a list that is tested in the second way must be right by construction. *Caller, by reading:* this concerns `cells/band_closing.py:503`, `cells/cell_form.py:233, 687, 689` and `cells/elimination.py:193, 234, 369, 372-374`. The reason for each is given on the pages `arith/backends.md`, `BallBackend.accumulate`, and `cells/cell_form.md`, "Lists of places"; the list of these calls also stands in `arith/balls.md`, `guard_indices`. (`cells/band_closing.py:268, 270` are not reached: no port acts on the band, `checks/mode_rule.py:65`.)
3. The five numbers f enclose the exact factor φ, a rational or a complex number with rational parts. *Caller:* `arith/balls.py:1170-1176`, by `rational_to_ball` (see the top of this page). The radius is at least the sum of the two radii of the parts.
4. `f_kind` fits: 1 only if φ is real; 2 only if φ = 1; 3 only if φ = ±2^j and the first number of f is exactly φ. *Caller:* `arith/balls.py:1172-1174`. Kind 0 is taken if and only if the imaginary part is not 0. Kind 3 needs low word 0, radius 0 and mantissa ±1/2; radius 0 means that the first number is exact.
5. The three arrays of the target do not overlap each other, nor X, nor the two lists. The lists are arrays of whole numbers of their own. The rest: *caller; there is no test.* All calls listed under "Used by" were read, and it holds in each:
   - *F and the strips Fy* are made as zeros (`cells/cell_form.py:1328, 1329, 1484, 1485`), F as three new arrays, the strips either so or as disjoint pieces of one block of host memory (`zero_strips`, `cells/elimination.md`). In `cells/cell_form.py` and `cells/band_closing.py` they are only written to, or handed to the elimination at the end; no line there reads X from them. In `cells/elimination.py:193, 369` X is a new product.
   - *New zeros of the same function* are the targets at `cells/cell_form.py:152, 161, 831, 833, 849`, `cells/band_closing.py:477` and `cells/elimination.py:372-374`. At `cells/cell_form.py:849` the target is one row of one such matrix and X one row of another. At `cells/elimination.py:373` X is a part of a stored matrix made before.
   - *The pair* at `cells/elimination.py:234` consists of the two arrays returned by `form_below_ball` and the array of radii of F, three different arrays. X is a new product.

   That `mm` and `hm` return new arrays is on the pages `arith/backends.md` and `arith/balls.md` (`short_product`). The page `cells/cell_form.md`, "No common memory", says the same for its calls.
   The Lean theorem asks this for the full rectangle: all places r·`ld` + c with 0 ≤ r < number of rows and 0 ≤ c < `ld`. So it does not cover a target that is a block of *columns* of a larger array whose other columns are X. No call read has such a target. The two targets found that are parts of larger arrays are a block of rows (`cells/band_closing.py:477`) and one row, read as a square matrix (`cells/cell_form.py:847-849`).
6. All places lie in the arrays. *Test and caller:* 2 for the target; shape and strides of X belong together (`arith/balls.py:1161`). The number of threads is at least mq·nq (`:946`).
7. The target has all three arrays. (For a missing low word or radius `load_cball` would read 0, but `store_ball` would write to address 0.) *Caller; `accumulate` does not test it* (`arith/balls.py:1162`). By reading, in every call the target comes from `zeros` (`arith/backends.py:326-330`), from `zero_strips` (`cells/elimination.py:94-122`), or from a leaf with three parts (`cells/elimination.py:230`), or it is a part of one; `view` keeps all three arrays (`arith/balls.py:306-308`).

**Concludes.** Outputs: the three arrays of the target, changed in place, and nothing else.
- Take a place (ρ(i), γ(j)), i < mq, j < nq, whose old ball enclosed T at least in the weaker sense. Then it now encloses T + φ·X'_ij, at least in the weaker sense. The balls at the other places of the target do not matter. Each place (ρ(i), γ(j)) is changed by exactly one thread, at most once.
- It does so in the full sense if X'_ij is not stored as exactly 0, and also if the old ball enclosed T in the full sense.
- All other places are unchanged.
- The radius stays in P.
- If X'_ij is stored as exactly 0 (high words and radius 0), the place is not touched. It encloses T = T + φ·0, in the sense in which it did before.

For the adjoint this means T + φ·X\*, with φ itself, not its conjugate.

**Computes.** For each (i, j): x = the ball of X'_ij; then y by the kind of factor:
- kind 0: `ball_mul_CC`(x, f); kind 1: `ball_mul_CR`(x, real part of f); kind 2: y = x; kind 3: `ball_scale2_C`(x, φ)
- target := `ball_add_CC`(target, y)

**Why.** Division with remainder gives each thread number below mq·nq one pair (i, j), and each pair occurs once; the other threads stop. By 2 different pairs belong to different places of the target. By 5 no thread reads a number that another one writes. So each thread works as if it were alone, and it reads one place of the target only, its own.
`load_as_complex` and `ball_conj_C` give a ball x that encloses X'_ij. For a real X the flag `conj_b` has no effect, as it should be. If x is stored as 0 with radius 0, then X'_ij = 0 by (B1) and (c). Otherwise y encloses φ·X'_ij in each kind: kinds 0 and 1 by the contracts of `ball_mul` and `ball_re_C`; kind 2 because φ = 1; kind 3 because φ is a double ±2^j. The contract of `ball_add_CC` gives the claim: it takes a target that encloses in the weaker sense, and its result encloses in the full sense. ∎

*Why 5 is needed.* Let the target be the matrix with rows (0, 1), (2, 0), and let X be the same memory, read as the transposed matrix. The exact sum has the entry 1 + 2 = 3 at both places. If one thread has already written 3, the other one computes 2 + 3 = 5.

*Duties supplied by reading.* No line tests three duties of the callers: the lists that are tested too late (item 2), no common memory (item 5), three arrays (item 7). If a list were wrong, the program could catch the failure and go on (`cells/block_leaves.py:304, 339, 378, 394`), and other arrays kept on the card might be damaged. By the pages named in item 2 no call hands over a wrong list.

*Example that satisfies all assumptions:* a 1 × 1 target (0, 0, 0, 0, 0), T = 0; X real, stored as (1, 0, 0); no lists; φ = 2, kind 3, f = (2, 0, 0, 0, 0). The target becomes a ball around 2 with a radius below 2^-102.
*Example for the weaker sense:* h = 1, l = 2^-52, imaginary part 0, radius 0. This target encloses h + l only in the weaker sense, as l = 2u·h.

**Used by.** `accumulate` (`arith/balls.py:1156-1181`, text `:948, 951`), through `arith/backends.py:316-318`. The calls: `cells/cell_form.py:152, 161, 166, 167, 187-190, 204-206, 214, 233, 235, 253, 487, 489, 557-561, 578, 590, 831, 833, 849, 851, 994, 998, 1130, 1133`; `cells/band_closing.py:268, 477, 503, 519`; `cells/elimination.py:193, 234, 369-374`.

**Open.** Nothing.

## Other functions

| name | lines | class | what it does |
|---|---|---|---|
| `ball_bound_C` | 52-52 | never called | as `ball_bound_R`, for a complex ball |
| `ball_conj_R` | 59-59 | never called | the ball itself; `arith/balls.py:354` leaves out the conjugation of a real formula |
| `ball_shuffle` | 74-81 | glue | each thread gets the three numbers of the thread whose number differs by the given bit pattern; used at `arith/balls.py:683` to add the results of 32 threads |
| `short_product_step` | 343-364 | part | one term k for four rows; described in `short_product_columns` |
| `short_product_store` | 368-390 | part | end of the sum, radius and output for four rows; described in `short_product_columns` |
