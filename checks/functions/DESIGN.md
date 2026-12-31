# The proofs behind `functions_checked.py`

Sections 1, 2 and 4 of the design note of 29 December 2026, under their old numbers, because the script names them. The other sections (price, stages, schedule) are left out, and with them the list of the needs line by line (the script calls it `CALLS_TORCH.md`; it is not part of this repository): the needs stand in section 4 of the script. The proofs below are proofs on paper and had a second reading, independent of the first. The error bounds they arrive at (Lemmas A, M, R, the Horner lemma, Theorems E and SC, claim (V) for every row of the table of section 2) are also theorems in Lean: [Audit/Common/FunctionCheck](../../Audit/Common/FunctionCheck/README.md). Where Lean and this text differ (some constants inside the proofs, some limits and cases of the statements), the Lean statements are the ones proved; the folder lists the differences. What stays by hand is named at the end of section 2. "Page" means a page of this audit; "row L1" and the like are rows of `Audit/Common/Assumptions.md`. u = 2^-53, η = 2^-1074, RN = rounding to nearest.

## 1. The basis

### 1.1 Pairs
A pair a = (h, l) stands for h + l, with |l| ≤ u|h|. The two exact steps are the program's own: `sum_exact` and `prod_exact` (`arith/kernels/exact_arith.cuh`). Their contracts are in Lean (`Audit/arith/kernels/exact_arith.lean`): h + l is exactly a + b; and exactly a·b up to η/2.

    add(a, b):  (s, e) = sum_exact(a.h, b.h);   return sum_exact(s, RN(e + RN(a.l + b.l)))
    mul(a, b):  (p, e) = prod_exact(a.h, b.h);  return sum_exact(p, RN(e + fma(a.l, b.h, RN(a.h * b.l))))
    root(a):    s = RN(sqrt(a.h));  (p, e) = prod_exact(s, s)
                return sum_exact(s, RN(RN(RN(RN(a.h - p) - e) + a.l) / (2 s)));   root(0) = 0

**Lemma A.** add errs by ≤ 4u²(|a| + |b|), also if the terms cancel, and also near 0.
*Proof.* Put W = |a.h| + |b.h|. RN(a.l + b.l) errs by ≤ u²W. |e| ≤ u(1+u)W and |RN(a.l+b.l)| ≤ u(1+u)W, so the next rounding errs by ≤ 2u²(1+u)W. The two exact sums err by nothing. Together ≤ 3.1u²W, and W ≤ (|a|+|b|)/(1−u). A sum of doubles below 2^-1022 is exact. ∎

**Lemma M.** mul errs by ≤ 8u²|ab| + 2η.
*Proof.* Put W = |a.h·b.h|. The term a.l·b.l is left out: ≤ u²W. RN(a.h·b.l) errs by ≤ u²W. The fma has a result ≤ 2u(1+u)W, so it errs by ≤ 2u²(1+u)W. The last sum has a result ≤ 3u(1+2u)W and errs by ≤ 3u²(1+2u)W. Sum ≤ 7.1u²W. Near 0 three steps lose ≤ η/2 each. ∎

**Lemma R.** For a > 0 with a.h ≥ 2^-900, root errs by ≤ 10u²·√a.
*Proof.* s² = a.h(1+ε), |ε| ≤ 2.1u. So |a.h − p| ≤ 3.1u·a.h, and this difference is exact (both numbers lie within a factor 2). d = a − s² = (a.h − p) − e + a.l. Its two roundings err by ≤ 4.2u²a.h and ≤ 5.3u²a.h. The division errs by ≤ 2.7u²√a.h more. Last, √(s²+d) − s − d/(2s) is ≤ d²/(8s³)(1+u) ≤ 1.3u²√a.h. Sum ≤ (4.8 + 2.7 + 1.3)u²√a.h. ∎

**Horner.** horner(c, z): q = c_n; for i = n−1, …, 0: q = add(c_i, mul(z, q)). The coefficients are pairs with a relative error ≤ 2^-106 (tested with exact numbers: ≤ 2^-107.8).

### 1.2 The reference E for e^x
x is a pair, |x| ≤ 746. ln 2 = L1 + L2 + L3 + rest. L1 is the nearest multiple of 2^-42, L2 of the remainder the nearest multiple of 2^-84, L3 the nearest double of what is left. The rest is ≤ 2^-138.

    k = rint(x.h * RN(1/ln 2))
    r = sum_exact(x.h, -k*L1);  r = add(r, (-k*L2, 0));  r = add(r, sum_exact(x.l, -RN(k*L3)))
    M = mul(r, horner(c, r)),   c_i = 1/(i+1)!,  i = 0..19

**Theorem E.** |1 + M − e^x·2^-k| ≤ 2^-96. If k = 0, then |M − (e^x − 1)| ≤ 2^-95·|e^x − 1| + 2η.
*Proof.*
1. *Reduction.* |k| ≤ 1076. k·L1 and k·L2 are exact: 42 bits and 11 bits. |r| ≤ 0.35. By Lemma A the two adds err by ≤ 1.5u² each. RN(k·L3) and the rest of ln 2 give ≤ 2·2^-127.9. So r errs by ≤ 2^-104.3. If k = 0, all steps are exact and r = x.
2. *Polynomial.* Let Q_i be the exact partial polynomials. As c_{i+1} ≤ c_i/2, |Q_i| ≤ 1.22c_i. By the lemmas step i adds an error ≤ (1.73 + 4.87 + 1)u²c_i ≤ 8u²c_i, and older errors are multiplied by ≤ 0.35. So q errs by ≤ 8u²·Σ0.35^i·c_i ≤ 9.8u².
3. (e^r − 1)/r ≥ 0.843 for |r| ≤ 0.35. With the last mul the relative error is ≤ (11.7 + 8.1)u² ≤ 20u². The terms left out are ≤ 1.21·0.35^20/21!/0.843 ≤ 2.14·10^-29 relative. Sum ≤ 2^-95. This is the second claim.
4. |e^r − 1| ≤ 0.42, and the error of r counts at most 1.42 times. 0.42·2^-95 + 1.42·2^-104.3 ≤ 2^-96. ∎
*Tested:* 1400 arguments; largest 2^-97.7 and, for k = 0, 2^-99.8.

### 1.3 The reference SC for sin x and cos x
x is a double, |x| ≤ 2^20. (The largest phase named on the pages is about 6600.) π/2 = P1 + P2 + P3 + P4 + rest: P1, P2, P3 are nearest multiples of 2^-32, 2^-65, 2^-98, P4 a double. The rest is ≤ 2^-152.

    |x| < 2^-32:   q = RN(x*x);  S = sum_exact(x, -RN(RN(q*x)/6));  C = sum_exact(1, -q/2)
    else           n = rint(x * RN(2/pi));   n = 0: r = (x, 0)
                   n != 0: s1 = x - n*P1;  (s2, e2) = sum_exact(s1, -n*P2);  (s3, e3) = sum_exact(s2, -n*P3)
                           r = sum_exact(s3, RN(RN(e2 + e3) - RN(n*P4)))
    (T)            n != 0 and |r.h| < 2^-61:  NOT SETTLED
    z = mul(r, r);  s = mul(r, horner(a, z)),  a_j = (-1)^j/(2j+1)!, j = 0..12;  c = horner(b, z), b_j = (-1)^j/(2j)!, j = 0..13
    n mod 4 = 0, 1, 2, 3:  (S, C) = (s, c), (c, -s), (-s, -c), (-c, s)

**Theorem SC.** If (T) does not stop it, S and C err by ≤ 2^-100·|value| + 2^-130. For |x| < 2^-32 or n = 0 the part 2^-130 is not there. In all cases the relative error is ≤ 2^-68.
*Proof.*
1. *Reduction, n ≠ 0.* Then |x| ≥ 0.78 and |r| ≤ 0.7855. The products n·P1, n·P2, n·P3 are exact (at most 53 bits, counted by the test). x and n·P1 are multiples of 2^-53, and their difference is below 1, so s1 is exact. The two sum_exact lose nothing. |e2| + |e3| ≤ 2.1u|s3| + u·2^-46. Each of the last roundings errs by ≤ u of this, and RN(n·P4), the subtraction and the rest of π/2 give ≤ 3·2^-132.6. So r errs by ≤ 4.2u²|r| + 2^-130.
2. *Sine.* z has a relative error ≤ 8.1u² and |z| ≤ 0.6171. |a_{j+1}| ≤ |a_j|/6. A step adds ≤ 7.4u²|a_j|. So q errs by ≤ 8.3u², and q ≥ 0.9. With the last mul: ≤ 17.4u² relative. Terms left out: ≤ 0.7855^26/27!/0.9 ≤ 1.9·10^-31. The error of r counts at most once, relatively. Sum below 4.7·10^-31 < 2^-100.
3. *Cosine.* |b_{j+1}| ≤ |b_j|/2. A step adds ≤ 14u²|b_j|, together ≤ 18.7u², and the cosine is ≥ 0.707. Terms left out: ≤ 4·10^-33. Sum < 2^-100.
4. *|x| < 2^-32.* The next terms are x^5/120 and x^4/24. The roundings are ≤ 3u·|x|³/6 and u·x². All is below 2^-100 relative. If x³ is lost near 0, then |x| < 2^-340 and the loss is nothing against x.
5. *Relative.* With (T) the value is ≥ 2^-61.1, so 2^-130 is ≤ 2^-68.9 of it. ∎
*(T) never stops anything:* by continued fractions a double with 0.5 ≤ |x| < 2^20 is at least 2^-60.5 away from every n·π/2, n ≠ 0 (computed with 400 bits). The test stays in the script all the same.
*Tested:* 2087 arguments, among them the neighbours of m·π/2; largest 0.26 of the bound.

### 1.4 Arithmetic that stays trusted
That `__dadd_rn`, `__dmul_rn`, `__fma_rn`, `__ddiv_rn`, `__dsqrt_rn` round once, and that the compiler does not reorder them. The audit assumes this already for the program's own kernels (`Assumptions.md`, sections 1 and 2; P1, P2). The script builds its kernel with the program's `arith/build.compile_source`, so with the same options.
The kernel also uses `rint` (one instruction, exact to the nearest whole number), `fabs`, `signbit`, comparisons, and the bits of a double. It takes exponents from the bits, not from `frexp`, and does not use `fmod`.

**Merged operations (a·b + c rounded once).**
- *In the check's own kernel* no product may be merged with a sum: `sum_exact`, `prod_exact` and all lemmas need the named roundings. Every sum, product, quotient and root of doubles there has its rounding in its name, and `-fmad=false` is set besides. The second reader looked through the text for a bare operator on doubles and found none. Since the change of 31 December 2026 there are two, the ends of the interval for `log2`: a whole number of size at most 1075, minus or plus 2^-20. Both are exact, and no product stands near them.
- *In PyTorch* merging is possible inside one call (`Assumptions.md`, section 2), never between two calls. The check does not care: it compares the finished value with the true one and uses nothing about how it was made.
- *The needs allow for it too.* Tried on a processor with the usual formulas for product and quotient, without merging and merged in both ways, 20,000 values each: product at most 1.83u, by a real factor 0.99u, quotient 3.12u, by a real divisor 1.92u.

## 2. The test of each function

The kernel gives for each entry a number v ≥ 0, or refuses it (v = +∞).
**Claim (V).** *If v ≤ 2^-45, the true relative error of the card's value y is ≤ v(1 + 2^-30) + 2^-64.* Here 2^-64 is u/2048.
**An entry passes a need of k·u (k ≥ 1) if v ≤ min(k·u·(1 − 2^-10), 2^-45).** Then the true error is ≤ k·u, because 2^-10·k·u pays 2^-64 and the factor.
Scaling by powers of two: numbers are scaled so that the larger part lies in [1, 2), in one step (two steps can lose bits on the way). This is exact, but for a smaller part that falls below 2^-1022. It then loses ≤ 2^-1075 beside a number ≥ 1.

| function | v | why (V) holds |
|---|---|---|
| **forward**: `exp`, `cosh`, `sin`, `cos`, `pow` | \|(y − R.h) − R.l\| / \|R.h\|, R the reference; refused if y/R.h is not in [1/2, 2] | y − R.h is exact. Two roundings are left. R errs by ≤ 2^-68 |
| `exp`: y·2^-k against 1 + M | | Theorem E |
| `cosh`: 2^-k·cosh x = ((1+M₊) + 2^-2k(1+M₋))/2, from E(\|x\|), E(−\|x\|); for k > 100 the second term is dropped (< 2^-200) | | all terms > 0 |
| **modulus**, `hypot(a, b)` | \|G\|/(2A), A = a²+b², G = y² − A, formed as pairs after scaling | y/ρ = √(1+g), g = G/A, and \|√(1+g) − 1\| ≤ \|g\|/2·(1+\|g\|). G errs by ≤ 13u²A |
| **`log`** | k, M = E(y); x' = x·2^-k; refused if x' is not in [1/2, 2]; δ = (M + (1 − x'))/x'; v = \|δ\|/\|y\| | δ = e^y/x − 1, so y − log x = log(1+δ), and this is ≤ \|δ\|(1+2\|δ\|). 1 − x' is exact. The sum errs by ≤ 2^-94·\|y\|, δ by ≤ 2^-93·\|y\| (k = 0: relative by Theorem E; else \|y\| > 0.34). log 1 must be 0 |
| **`log1p`** | the same with 1 + x as a pair: k = 0: δ = (M − x)/(1+x); else δ = (1 + M − (1+x)2^-k)/((1+x)2^-k). For \|x\| < 2^-64: v = \|y − x\|/\|x\| | as `log`. For small x: \|log(1+x) − x\| ≤ x² |
| **`pow`**(x, p), x > 0 (for x < 0 and p a whole number: \|x\|^p with the sign of (−1)^p) | L = y₀ − (δ − δ²/2) with y₀ any guess for log x and δ from the row `log`; NOT SETTLED if \|δ\| > 2^-45·\|y₀\|. Then forward against E(mul(L, p)) | L errs by ≤ 2^-92 relative (rest δ³/3). \|p·log x\| ≤ 745, so x^p errs by ≤ 2^-82 |
| **`tan`** | \|y·C − S\|/\|S\| | \|y − S/C\| = \|yC − S\|/\|C\| |
| **`atan2`, `angle`** at the point (X, Y), ρ = √(X²+Y²) | S, C = SC(y); D = (S·X − C·Y)/ρ; v = \|D\|/\|y\|. Refused if \|y\| > 3.15, C·X + S·Y ≤ 0, \|D\| > 2^-30, or y and Y have different signs | D = sin(y − θ) for the true angle θ, and cos(y − θ) > 0. A difference of 2π is shut out by the signs. The sign of a zero Y counts: for Y = ±0, X < 0 the angle is ±π. Both products are ≤ ρ·\|y\|(1+…), so the errors are relative to \|y\|. For Y = 0, X > 0 y must be 0 |
| **`acos`** x | the same at the point (x, √((1−x)(1+x))), y ≥ 0 | (1−x), (1+x) are exact pairs, then Lemmas M and R |
| **`asin`** x | the same at (√((1−x)(1+x)), x) | as `acos` |
| **`log2`** (monitor only) | test without v: with x = m·2^e, 1/2 ≤ m < 1, demand e − 1 − 2^-20 ≤ y ≤ e + 2^-20; +∞ gives +∞ | log₂x lies in [e − 1, e), so this is an absolute error ≤ 1 + 2^-20. The only use is `arith/range_monitor_torch.py:385`: two such values are added and compared with −1000. What follows there (each product ≥ 2^-1003) still follows with this bound. See 2.2 |

*Complex functions.* The value is y = y₁ + iy₂. The four real products are formed as pairs. "left" is the modulus of a difference of pairs. Moduli in denominators, and in "left", are √(a²+b²) in doubles after scaling. The kernel calls no library function, except a guess for log in `pow`, and any guess is allowed there.

| function | v |
|---|---|
| product a·b | left(a·b − y)/(\|a\|\|b\|) |
| quotient a/b, 1/b, array by real array | left(y·b − a)/\|a\|. If a and b are real, Im y must be 0 (needed in `defect/projected`), and the need may be a smaller one |
| root of c | left(y² − c)/(2\|c\|), and y on the side of the principal root: Re y > 0 if Re c > 0; else Re y ≥ 0 and Im y with the sign of Im c (the sign of a zero counts). As for the modulus: y/√c = √(1+γ), \|γ\| = 2v |
| sin c, cos c, c = a + ib | left(sin a·cosh b + i·cos a·sinh b − y)/cosh b, from SC(a) and E(±\|b\|); for `holds/covers.py` also left/(9u·cosh b + 20u·\|value\|) ≤ 1 − 2^-10. If b = 0, Im y must be 0. A value that is not finite: see below, with a rule of its own for `holds/covers.py:211` |
| e^(a+ib) | left(e^a(cos b + i·sin b) − y)/e^a |

**Results near 0.** Row L1 allows a fixed loss there, and an entry may also pass by it:
- *modulus:* |y − ρ| ≤ 3η, only if ρ < 2^-1022. (`bounds/cell_polynomials.py:192`: 16η. `holds/covers.py`: no loss, so 0 never passes for c ≠ 0.)
- *product:* each part may be off by η, besides an error of modulus ≤ k·u·|a||b|.
- *quotient by a real number:* the same with η/2 in each part. By a complex number: no loss.

The comparison is made after the scaling. Before it, 3η(1 − 2^-10) would be rounded back to 3η, and a loss of 3.49η to 3η. For products and quotients the loss is compared by pairs, so it is exact to a factor 1 + 2^-100.
**Not finite.** A value that is not finite is accepted only if an argument is not finite, or if the reference shows that the true value is at least 2^1024 (up to a few u; for complex numbers: one of its parts), or at a pole (log 0, 1/0). It must be the value that L1 names. A finite value for an argument that is not finite is accepted only for the few limits (e^-∞ = 0). Everything else is refused, with one exception:
*Complex sine and cosine at `holds/covers.py:211`.* If c is finite, a part of the value is not finite and |Im c| > 700, the value is accepted without a comparison. The report counts these values apart, as "DISCS WITHOUT A CLAIM". At |Im c| ≤ 700 a value that is not finite is refused as before (cosh 700 is far below 2^1024), and so is every wrong finite value. The reason stands in 2.2.
**Not settled:** |x| > 2^20 for sin and cos, x < −746 for `exp`, |p·log x| > 745 (but +∞ is accepted where x^p is above the range), x < 0 for `pow` if p is not a whole number, an angle between 0 and 2^-900.

*Tested* (`design_test.py`): all rows but `log2`, 18 functions, 136,000 values. Each value was the right double, moved by 0 to 6 doubles. v agreed with the true error to 0.0003u for `log1p`, to 5·10^-12 u for the others. No near value was refused, no error was missed. This tests the formulas, not a kernel.

**Second reference.** For each place the kernel also returns the index of the entry with the largest v. In each unit the script computes this entry and up to 200 others, taken from the first calls of the place, with python-flint (Arb, 1300 bits). It must agree with v to u/1000. This tests the kernel and the proofs on real arguments. It is no part of the proof.

### 2.1 What the second reader changed
Each line is a wrong value that the kernel let pass before. The first five lines, and the imaginary part of line six, were shown without a card, with the kernel compiled for the processor (line two for the modulus and the complex functions). They are now tests in `test_functions_checked.py` (part 3b). The needs in the last two lines were found by reading.

| place | wrong value that passed | how likely in the run checked |
|---|---|---|
| angle, Y = ±0, X < 0 | −π for +π | `enclosures.py:469` and `cell_models.py:426` take the absolute value at once: harmless. `projected.py:214` adds two angles first; there it could matter, but only for a real part ≤ 0 and an imaginary part 0 |
| value +∞ | for exp and modulus if the true value was up to 2^-45 below the largest double; for complex exp, sine and quotient already from about 2^1022 on | only for numbers near 10^308 |
| loss near 0 | modulus off by 3.49η for 3η, product by 2.5η for 2η; just above 2^-1022 a modulus off by 6u | only for results near 2^-1074 |
| losses of products | 2η in one part, where L1 says η | the same |
| quotient, and product, scaled in two steps | off by 4u at a need of 3u, if the divisor is above about 2^1010 | only at such sizes |
| quotient of real numbers in complex form | an imaginary part that is not 0; and 16u where `defect/projected` needs 8u | possible, so this one matters |
| lines not in the table | product by a real factor 3u, quotient by a real one 16u, where L1 says one rounding (u) and 2u + u² | possible, so this one matters |

A norm of an order other than 0, 1, 2, ∞ uses `pow` inside. The recorder now reports it as a problem.

*Tested after the change:* v against the true error at 22,922 values of 16 functions over nearly all exponents, with arguments beside multiples of π/2 up to 2^20 and parts of very different size: largest gap 0.00014u, no wrong verdict at a need of 6u. Theorem E at both ends of the reduction for every k: 2^-97.5. Theorem SC at 20,630 arguments (beside multiples of π/4, at 2^-32, at 2^20, down to 2^-1074): 0.29 of the bound. Lemmas A, M, R with cancellation: 2.8, 5.4 and 2.9 u² (4, 8 and 10 claimed).

*Refused though right, or left open (safe, but a unit can fail by it):* e^x below 2^-1022, also when it is rounded to 0; `hypot` below 2^-1022; an angle below 2^-900; a complex quotient by a complex number below 2^-1022.

### 2.2 Two rules changed on 31 December 2026
**`log2`.** Before, the test was e − 1 ≤ y ≤ e. It refused the value −51.00000000000001 for x = 2^-51, which is off by one unit in the last place. The true logarithm of a power of two is itself an end of the interval, so an ordinary error can leave it.

**`holds/covers.py:211`.** Before, a value that was not finite was accepted there only if the reference showed that a part of the true value is at least 2^1024. It was refused or left unsettled where it is harmless.
- *Where the value is used.* `param_map` (`holds/covers.py:230-271`) forms this sine and cosine for every piece. It takes them only for polar pieces (kind 2). There the argument is an angle, continued to complex numbers, and its imaginary part has size at most 5.5. For all other pieces `select` throws the two discs away. In Lean: `Audit/holds/coversCosSin.lean`, `cos_sin_unused` (the discs for ρ, z and R of a piece of kind 0 or 1 do not depend on them).
- *If one were taken all the same:* a centre that is not finite gets a radius that is not finite (`holds/covers.py:171-175`). Such a disc claims nothing, and the callers turn it into the bound +∞.
- *What is claimed.* The error bound for a value that passes is unchanged. For a value accepted by this rule nothing is claimed. The page of `Disc.cos_sin` assumes the bound only for finite values, and `csin_line211` in Lean gives exactly that.

*Tested* (`test_change.py`, without a card): at 6292 arguments of `log2` the right values pass, and values moved by 2 are refused. At |Im c| ≤ 700 no value that is not finite passes; above 700 all planted ones are accepted and counted apart; without the flag of line 211 nothing changed. The 21 other kinds give the same v, codes and counts at 34,649 arguments. With the text of the program: replacing sine and cosine by "not a number" changes no bit of ρ, z, R, x, Q for pieces that are not polar.

**Lean.** Done, in [Audit/Common/FunctionCheck](../../Audit/Common/FunctionCheck/README.md): Lemmas A, M, R; one lemma for Horner; the rests of the series; Theorems E and SC; ln 2 to 2^-138 and π/2 to 2^-152 as statements on fractions; one theorem for each row, joined in `All.lean`. Not by Lean:

- That the Lean definitions (`Kernel.lean`) say the same as the C text of the kernel: by reading. Nothing in Lean compares the two.
- `pow` with a start value of the logarithm that is not finite, or beyond about 10^9: there the conversion to a 32-bit integer on the card is not the Lean definition. By the argument in the folder, such an entry stays unsettled.
- The rounding of the card (each basic operation rounded once, as IEEE 754 prescribes) and the compiled kernel doing what its text says are assumptions of the theorems.
- What is accepted when an argument is not finite follows the rules of this design; these are not theorems. For the values accepted without a comparison at `holds/covers.py:211` the theorem says only that they are not finite and that |Im c| > 700. The loading and counting of the entries, the comparison of equal bits, the recorder and the other Python code are not in the model.

## 4. Why a pass settles the run checked
The second computation is an execution of the same source on the same data. In it the errors of the functions are not assumed but checked. So the pages prove the properties of its results. If the stored results of the first run are the same bits, the properties hold for them. How the first run got them does not matter.
