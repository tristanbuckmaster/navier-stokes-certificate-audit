# What `cublas_arb.jl` tests, and why each of its rules is right

These are proofs by hand, not in Lean. They are about the program `cublas_arb.jl` of this folder; functions are named with their lines in that file. The program is the authority: what is written here describes what it does.

## 0. What is tested

A matrix product C = A·B of the card has real or complex factors, inner size K. One *number* is the real or the imaginary part of one entry of C. It has J real products x_k·y_k, k = 1 .. J, where J = K for real factors and J = 2K for complex ones (the real part takes Re·Re and −Im·Im, the imaginary part Re·Im and Im·Re; `check_call`, lines 825-850). Let Σ = Σ_k x_k·y_k and S = Σ_k |x_k·y_k|, both exact. u = 2⁻⁵³.

**The test.** For a finite C whose row of A and column of B are finite:

    |C − Σ| < (J + 1/20)·u·S + A,        A = J·2⁻¹⁰⁷⁵ on the lines with an allowance, else A = 0.

Where S = 0, a number passes exactly if C = 0 (also on lines with an allowance). So a pass means: |C − Σ| is strictly below the bound if S > 0, and C = Σ = 0 if S = 0. In the form the program uses, with both sides multiplied by 20·2⁵³:

    20·2⁵³·|C − Σ| < (20J + 1)·S  [+ 20J·2⁻¹⁰²²].

J is that of the call, also where places with zeros are left out. Which lines have an allowance ("loss" and "report", and "type" for complex factors) and the largest J of each line stand in `TABLE` (lines 144-170; used in `check_mapped`, lines 1105-1114). A call passes only if its line is in the table, its J is not above that largest J, and every number passes or is accepted as not finite (section 9). Line `models/cell_models.py:362` is a proposal: it is tested and reported, and nothing is asked. At `bounds/cell_polynomials.py:337` the `summary` command also asks that the two J of a unit add to at most 100.

The sign of diagonal numbers at `holds/enclosures.py:741` is **not** tested here; the [first check](../cublas/README.md) tests it.

## 1. What is used of Arb and FLINT

Doubles enter Arb exactly. A *ball* is a midpoint and a radius; a *mag* is a bound of 30 bits. Both have exponents of unlimited size, so nothing overflows or underflows in them. The proofs use the following, and only for soundness these properties are needed:

| what | functions | property used |
|---|---|---|
| exact entry | `arb_set_d`, `arb_set_ui`, `arb_set_si`, `arb_zero`, `arb_mul_2exp_si`, `fmpz_set_si`, `fmpz_mul_2exp`, `mag_mul_2exp_si` | the value is exact |
| ball arithmetic | `arb_add`, `arb_sub`, `arb_sub_fmpz`, `arb_abs`, `arb_mul_ui`, `arb_addmul`, `arb_dot`, `arb_mat_mul_block`, `arb_mat_add`, `arb_mat_sub`, `arb_add_error_mag` | the result contains every exact result for points of the input balls (with `arb_add_error_mag`: widened by the mag) |
| predicates | `arb_lt`, `arb_le`, `arb_is_zero`, `arb_is_positive` | true only if it holds for all points; `arb_is_zero` only for the ball {0} |
| upper bounds | `arb_get_mag`, `mag_set_ui`, `mag_set_ui_2exp_si` | not below the value |
| lower bounds | `arb_get_mag_lower`, `mag_set_d_lower`, `mag_set_ui_lower`, `mag_set_fmpz_lower`, `mag_mul_lower`, `mag_div_lower` | not above the value (of its modulus) |
| comparison | `mag_cmp` | exact |
| whole numbers | `fmpz_mat_mul`, `fmpz_get_signed_uiui` | the exact product; the two 64-bit halves of a 128-bit number, high first |

Also used: the sizes of FLINT's structures (48 bytes for a ball, 16 for a mag; asked at the start of a check) and the layout of its matrix of whole numbers (`WholeMat`, lines 101-111). Whatever FLINT calls inside `arb_mat_mul_block` and `fmpz_mat_mul`, a BLAS included, is part of what is trusted; the program sets the BLAS to one thread. Julia and the processor are trusted to compute with whole numbers correctly and to keep small (denormal) doubles, which the tests `v == 0` rely on. The self-test compares verdicts with exact whole-number arithmetic.

## 2. From a ball to a verdict: the last step

`inequality` (lines 486-498) gets balls T ∋ C − Σ and S̄ ∋ S. It forms L = 20·|T|·2⁵³ and R = (20J + 1)·S̄ [+ 20J·2⁻¹⁰²²] and passes only if `arb_lt(L, R)`. If S̄ is the ball {0}, it passes exactly if C = 0. If S̄ is not certainly positive, nothing passes.

*Proof.* The exact left and right sides lie in L and R. `arb_lt` is true only if every point of L is below every point of R. Dividing by 20·2⁵³ gives the test of section 0. ∎

**Two tries** (`with_sums`, lines 587-594). First with T and S̄ at 128 bits. A number that does not pass is formed again from the doubles at 4400 bits (`single!`, lines 430-449) and tested once more. A finite number with finite factors fails only after this second try.

**At 4400 bits nothing has to round.** A finite double is a whole multiple of 2⁻¹⁰⁷⁴ below 2¹⁰²⁴ in modulus. So a product of two is a multiple of 2⁻²¹⁴⁸ below 2²⁰⁴⁸. The program asks J ≤ 2⁴⁰ (line 816), so S and every partial sum are below 2²⁰⁸⁸, and |C − Σ| is below 2²⁰⁸⁹. Then 20·|C − Σ| (times a power of 2) needs at most 2089 + 5 + 2148 = 4242 bits, and (20J + 1)·S + 20J·2⁻¹⁰²² at most 2088 + 46 + 2148 = 4282 bits. Both are below 4400. So the second verdict can be that of exact arithmetic. That Arb then returns radius 0 is a property of Arb; no pass depends on it, since a radius can only make a number fail.

## 3. Rule Z: places with zeros are left out

*Statement.* Let all numbers of A and B of a pair be finite. A term of a part may be left out if the column of A that it takes is 0 in all rows, or the column of B is 0 in all columns. J stays that of the call.

*Proof.* Each such product is 0 times a finite number, so 0. Σ and S do not change, and nothing else of the call enters the test. ∎

*In the program* (`check_call`, lines 823-847). `scan_rows!` and `scan_places!` (lines 266-297) find the zeros and ask that all numbers are finite; if one is not, no term is left out. If all terms could go, one stays, so that C = 0 is still tested.

The exporter leaves out places in the same way before it writes (`places_kept` in `cublas_export.py`; [FORMAT.md](FORMAT.md), section 4). The checker **cannot see** what the exporter left out: that rests on the exporter. It refuses a bundle with places left out and a number in the file that is not finite (line 827).

## 4. Rule B: blocks

*Statement.* The columns, rows and places of a call may be cut into pieces; the balls of the pieces of the inner index are added.

*Proof.* A sum of balls that contain the parts of a sum contains the sum. ∎

*In the program:* `pieces` (lines 217-229) asks that the ranges cover 1..n once each; `balls!` (lines 399-428) starts from C (or from 0 for S) and subtracts (or adds) each piece; `check_part!` (from line 770) walks over all rows and columns; `check_call` asks at the end that the numbers judged are pairs·M·N·(1 or 2), and `note!` asks in the self-test that no number is judged twice. Which way a block is computed (`which`, lines 751-768) is chosen by the time it took; every way is a proof, so the choice changes no verdict.

The ways are `dot` (`arb_dot`, one number at a time), `mat` (`arb_mat_mul_block`), and `cut` and `long` (section 6). Numbers whose factors are not finite are set to 0 in these balls and judged by section 9 alone.

## 5. Rule Q: a pass without S

*Statement.* Let v be any integer, T a ball that contains (C − Σ)·2⁻ᵛ, t ≥ every |point of T|, c ≤ |C|·2⁻ᵛ, and ρ ≤ (20J + 1)/(20·2⁵³ + 20J + 1). If t < ρ·c, then 20·2⁵³·|C − Σ| < (20J + 1)·S.

*Proof.* Put M = 20·2⁵³ and N = 20J + 1, and scale Σ, S, C by 2⁻ᵛ. Then (M + N)·t < N·c. Since S ≥ |Σ| ≥ |C| − |C − Σ| ≥ c − t, we get M·|C − Σ| ≤ M·t < N·(c − t) ≤ N·S. ∎

A number with S = 0 cannot pass this way: then |C| = |C − Σ| ≤ t, and t < ρc ≤ ρ|C| is impossible.

*In the program.* `set_bounds!` (lines 452-460) forms ρ with the numerator rounded down, the divisor up and the quotient down. `quick` (lines 463-471) takes t = `arb_get_mag`(T), c rounded down, ρc rounded down, and asks t < ρc with `mag_cmp`.

*T exactly 0* ("equal"). Then C = Σ: the test holds if S > 0; if S = 0 then C = 0.

## 6. Rules C and D: factors cut to whole numbers

The ways `cut` and `long` (`judge_whole!`, lines 686-747) are taken only if all factors of the pair are finite.

### Rule C: what the cut loses

*Statement.* Let q, r be integers, X_k = x_k·2⁻q, Y_k = y_k·2⁻ʳ, and a_k, b_k these numbers cut toward 0 to whole numbers. Say a row *has a loss* if a_k ≠ X_k for some k, and the same for a column. Then

    |Σ·2^−(q+r) − Σ a_k·b_k|  ≤  [row has a loss]·Σ_{y_k≠0} (|b_k| + 1)  +  [column has a loss]·Σ_{x_k≠0} (|a_k| + 1).

*Proof.* X_k·Y_k − a_k·b_k = (X_k − a_k)·Y_k + a_k·(Y_k − b_k). Here |X_k − a_k| < 1, and it is 0 for all k if the row has no loss; |Y_k| ≤ |b_k| + 1, and Y_k = 0 if y_k = 0. Also |a_k| ≤ |a_k| + 1, a_k = 0 if x_k = 0, |Y_k − b_k| < 1, and it is 0 for all k if the column has no loss. Add over k. ∎

Each row has its own q and each column its own r; 2^−(q+r) is one factor of the whole number and cancels in the test.

*In the program* (`field`, `mantissa`, lines 598-602; `cut!`, lines 612-646).

- A finite double is |v| = n·2^(f−1075) with whole n < 2⁵³ and f from 1 to 2046 (`field`; 1 for denormals), so |v| < 2^(f−1022).
- With *top* the largest f of the line and q = top − 1022 − bits, |v|·2⁻q < 2^bits.
- |v|·2⁻q = n·2ˢ with s = f − 1075 − q ≤ bits − 53. If s < 0, the whole number is n shifted right by −s, and there is a loss exactly if shifting back does not give n (a shift by 64 or more gives 0). If s ≥ 0 nothing is lost. The sign is put back afterwards, so the cut is toward 0.
- `size` of a line is the sum, over its places with v ≠ 0, of (⌊|a|/2^g⌋ + 1), where g = max(bits − 41, 0). Since |a| + 1 ≤ (⌊|a|/2^g⌋ + 1)·2^g, size·2^g is not below the sum of (|a| + 1) in rule C. For s > 0 the floor is n shifted right by g − s ≥ 12.
- Each term of `size` is at most 2⁴¹ and there are at most 2²⁰ places (the test in `which`), so `size` ≤ 2⁶¹, and e = (size of the column, if the row lost) + (size of the row, if the column lost) ≤ 2⁶² fits. So |Σ·2⁻ᵘ − q_ab| ≤ e·2^g, with u = q + r and q_ab = Σ a_k·b_k.

*The widths.* `long`: bits = 125. `cut`: bits = min(61, ⌊(126 − L)/2⌋), where K < 2^L and K is the number of places; then |q_ab| ≤ K·2^(2·bits) < 2¹²⁶.

*The product.* With `product = arb` (the default, line 212) the whole numbers are set into balls of radius 0 and multiplied by `arb_mat_mul_block`, which gives a ball that contains q_ab. With `product = whole`, `fmpz_mat_mul` gives q_ab itself. The result files name the choice in the line `method`.

### Rule D: the ball for the difference

**`difference!`** (lines 649-661: `long`, and `cut` with `arb`). Write |C| = m·2^(f−1075) as above and g' = f − 1075 − u. It asks −900 ≤ g' ≤ 900; then C·2⁻ᵘ is a double, exactly. T = C·2⁻ᵘ − q_ab in ball arithmetic at 128 bits, and the radius is then widened by e·2^g, rounded up. So T contains (C − Σ)·2⁻ᵘ. ∎

**`short!`** (lines 665-683: `cut` with `whole`). It asks 0 ≤ g' ≤ 73; then C·2⁻ᵘ is a whole number below 2¹²⁶, and d = C·2⁻ᵘ − q_ab is exact in 128 bits (|d| < 2¹²⁷). Let high = ⌊d/2³²⌋; it asks |high| < 2⁶². Then T = high, with radius ⌊e/2^(32−g)⌋ + 2 (rounded up) unless d = 0 and e = 0. *T contains (C − Σ)·2^−(u+32):* that number is d/2³² plus something of modulus at most e·2^g/2³²; 0 ≤ d/2³² − high < 1; and e/2^(32−g) < ⌊e/2^(32−g)⌋ + 1. If d = 0 and e = 0, C = Σ and T is exactly 0. ∎

If one of the things asked does not hold, the number is left over. Otherwise rule Q (with v = u, or u + 32 for `short!`) or "equal" may pass it. What remains goes to rule L and then to section 8. A block of these ways never says "failed".

## 7. Rule L: a lower bound of S

Used in a block where more than 1 in 16 numbers are left over (line 719); that happens when the sums cancel.

*Statement.* Let a'_k, b'_k be |x_k|·2^−q', |y_k|·2^−r' cut to whole numbers, l = Σ a'_k·b'_k, and σ ≤ (20J + 1)/(20·2⁵³). Let T contain (C − Σ)·2⁻ᵛ and t be an upper bound of |T|. If t < σ·l·2^(q'+r'−v), then 20·2⁵³·|C − Σ| < (20J + 1)·S.

*Proof.* The cut makes no factor larger and none negative, so l·2^(q'+r') ≤ S. Hence |C − Σ|·2⁻ᵛ ≤ t < σ·S·2⁻ᵛ. ∎

This does not use the allowance, which would only enlarge the right side. If S = 0 then l = 0 and nothing passes here.

*In the program.* The cut has 27 bits (`L_BITS`), with the product of section 6 (lines 719-731). T is the same ball as for rule Q. `shift` = q' + r' − v brings l into the units of T. `below` (lines 474-483) takes l and σ·l rounded down and t rounded up.

## 8. The numbers left over

For each one (`judge_whole!`, lines 733-745; for `dot` and `mat`, `judge!`, lines 557-584): T = C − Σ is formed, here or before; then "equal", rule Q, and at last S as a ball and section 2. Where many numbers of a block of `dot` or `mat` need S, it is formed for the whole block in the same way.

## 9. Numbers that are not finite

`judge!` and `judge_whole!` send every C that is not finite, and every number with a factor in its row of A or column of B that is not finite, to `nonfinite` (lines 501-531). No rule above is used for them.

- A **finite** C fails here. So a number that passes has finite factors.
- For **complex** factors, C = NaN is accepted if a factor of the row or column is not finite (an IEEE complex multiplication can turn an infinity into NaN).
- Otherwise the terms are classed: *NaN* (a NaN factor, or 0 times infinity); *infinite* with a sign; or finite, with the positive and the negative products summed exactly at 4400 bits. Say *up* if there is a +∞ term or the positive products sum to at least 2¹⁰²², and *down* the same for the negative ones. Accepted are: NaN if there is a NaN term, or both *up* and *down*; +∞ if there is no NaN term, no −∞ term, and *up*; −∞ if there is no NaN term, no +∞ term, and *down*.

So an accepted number with C = −∞ has a product below 0, and an accepted number that is not finite has a factor that is not finite or S ≥ 2¹⁰²². This is a statement about what the card may return in such a case, not an error bound.

## 10. What these proofs do not cover

- That the files hold the factors and results of the card, and that the places left out by the exporter were zero.
- The reading of the files, their checksums, the claims, and the `summary` command, which asks that each unit has one clean execution with all its calls passed. These are code, not mathematics; the self-test puts damaged files through them.
- The rightness of Arb and FLINT (section 1), of Julia and of the processor.
- Anything about other products than those exported.
