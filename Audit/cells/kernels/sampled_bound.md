# cells/kernels/sampled_bound.cu

This program for the card evaluates a finite Fourier sum g(x,a,b) at many sample points. x is a point in (r,z); a and b number equal angles. The values are vectors in ℝ³ or ℂ³, or 3×3 matrices.
It is started twice for each field. The first pass proposes a number U₁ (and L₁ for symmetric matrices). The second pass tests at every sample that |g| ≤ U₁, or that L₁ ≤ g ≤ U₁ in the sense of quadratic forms.
Only the second pass matters for the result. It answers by one number: 0 if every sample has passed.
The only user is `sampled_bound` (`cells/suprema.py:108-159`); the bounds go into the constants of the cells.

## Notation (used by all sections)

- u = 2⁻⁵³, h₀ = 2⁻¹⁰⁷⁵ (the largest loss of one operation by underflow). RN is rounding to nearest. For complex e: |e|₁ = |Re e| + |Im e|.
- The kernel is compiled without merging products and sums (`arith/build.py:23`). So each operation in the text is one rounded operation of IEEE 754, also those written with plain signs. *Specification (compiler, CUDA).* If a later translation merged products and sums, the conclusions would still hold (by hand, one reader; `Common/Assumptions.md`, section 8, P1):
  1. The first pass and `eigen_range` only propose a place and a shift.
  2. The vector test (128-129) and the `scale` of `hermitian_positive` (38-39) are sums of terms ≥ 0. Merging takes one rounding away.
  3. An entry of the Gram matrix (148-151) gets at most as many roundings as counted, and the imaginary part of its diagonal is not used. The sum of U₁² and such an entry (159-161) loses one rounding; if U₁² is too large, the merged sum is infinite too, or finite and right.
  4. In the differences with L₁ and U₁ (134-137) the components come from named fused operations. So there is no product left to merge.
- n = number of harmonics, G = number of groups (harmonics with the same l stand together), N1 and N2 = numbers of angles a and b.
- V(x,h,c) are the exact coefficients at the point x, for harmonic h and component c. The kernel gets only the high words h of balls (h, l, ρ) that enclose them (`Common/Words.md`, section 2); so |l| ≤ 2u|h|.

## `hermitian_positive` (lines 23-43)

H is the Hermitian 3×3 matrix with real diagonal d₁, d₂, d₃ and entries e₁₂, e₁₃, e₂₃ above it. Put Y = max(|d_i|, |e_ij|₁).

**Assumes.** Nothing about the nine numbers: they may be any doubles, also infinite or "not a number". *Specification:* IEEE arithmetic with gradual underflow; a comparison with "not a number" is false.

**Concludes.** One output, true or false. Nothing else is changed. If it is **true**:
1. all nine numbers are finite;
2. d₁ > 0 and d₁d₂ > |e₁₂|²;
3. x\*Hx ≥ −10⁻³²·Y·|x|² for all x ∈ ℂ³.

If it is false, nothing is claimed. The function does **not** say H ≥ 0. Example: diagonal (10⁴⁰, 10⁻²⁰⁰, 10⁻¹²⁰), above it only e₂₃ = 1.00011793·10⁻¹⁶⁰ ≠ 0. Its square underflows, the test passes, and the least eigenvalue is about −2.4·10⁻²⁰⁴. The term with Y covers this.

**Computes.** The exact objects are d₁, the minor m = d₁d₂ − |e₁₂|² and the determinant D = d₁d₂d₃ + 2Re(e₁₂e₂₃ē₁₃) − d₁|e₂₃|² − d₂|e₁₃|² − d₃|e₁₂|². With rounded operations:
- p = RN(d₁d₂), m₁₂ ≈ |e₁₂|², m' = RN(p − m₁₂);
- D' ≈ D, summed in the order above;
- S' ≈ |pd₃| + 2|e₁₂|₁|e₁₃|₁|e₂₃|₁ + |d₁||e₂₃|² + |d₂||e₁₃|² + |d₃||e₁₂|².

The answer is true if d₁ > 0, m' > RN(5u·RN(|p|+m₁₂) + 10⁻²⁹⁰) and D' > RN(16u·S' + 10⁻²⁹⁰).

**Why.** *Finite.* If d₁, d₂ or e₁₂ is not finite, then the first or the second comparison has "not a number" or +∞ on the right, and is false. If d₃, e₁₃ or e₂₃ is not finite, then S' is not finite, and the third is false. The same holds if a product overflows.
*Sign.* The relative error of m' is at most 3u against 5u, that of D' at most 8.01u against 16u. Underflow costs D' at most 13h₀Y beyond the constant. So m ≥ 0.9·10⁻²⁹⁰ and D ≥ −13h₀Y, hence D/m ≥ −10⁻³²Y. Then use
d₁m·x\*Hx = m|d₁x₁+e₁₂x₂+e₁₃x₃|² + |mx₂+cx₃|² + d₁D|x₃|², where c = d₁e₂₃ − ē₁₂e₁₃. ∎

**Used by.** `sampled_extremes`: lines 134 and 136 (symmetric matrices), line 160 (operator norm).

**Open.** Nothing.

## `sampled_extremes` (lines 66-183)

One block of 128 threads treats one point x and up to 16 angles a, with all angles b. Line 66 is the template line; the name stands in line 68. The two template numbers are the shape (0 vector, 1 matrix, 2 symmetric matrix) and "complex or real field".

**Assumes.**
- The array of values holds the high words of balls that enclose V, without gaps, in the order point, harmonic, component. *Caller: `cells/suprema.py:111-113, 132`. That the balls enclose is concluded by `CellSuprema.values_at_nodes`, if no fault was reported; this is tested after the call (`cells/suprema.py:249, 268`).*
- 9 components for a matrix, 3 for a vector; 1 ≤ G ≤ 16; the harmonics are sorted by l; for a complex field G = 1 and N2 = 1. *Test: `cells/suprema.py:117-121`; G ≥ 1 since n ≥ 1.*
- 1 ≤ n < 2²⁰. *Test: `cells/suprema.py:122`. Caller for n ≥ 1: `cells/suprema.py:238-242` and `:260-262`.*
- The two tables of angles hold numbers w₁(h,a), w₂(j,b) that differ from e^{2πi n_h a/N1} and e^{2πi l_j b/N2} by at most u(1+2⁻⁴⁰). *Caller: `cells/suprema.py:123-124` with `phases` (`:84-87`) and `roots_of_unity`, which concludes it.*
- The list of groups holds the first place of each value of l, then n. *Caller: `cells/suprema.py:125`.*
- N1, N2 ≥ 1. *Caller: `cells/suprema.py:177, 264, 267`.*
- The grid of blocks has all points in one direction and ⌈N1/16⌉ in the other, and the shared memory has room for 16·G·(3 or 9) complex numbers. *Caller: `sampled_bound_launch`, see there.*
- All indices fit their types: 32 bits for the numbers of points, angles and threads, 64 bits for places in the arrays. *Caller: section `sampled_bound` of the page of `cells/suprema.py`, with the arithmetic there.* One exception: the place in the output of the first pass (line 181) is formed from unsigned numbers of 32 bits. If it wrapped around, a number would land at a wrong place inside the array. This is harmless, since the first pass gives only proposals. The second pass writes only the place 0.
- The result array is long enough and holds zeros at the start. *Caller: `cells/suprema.py:128-129`.*
- In the second pass for a norm: U₁ ≥ 0. *Caller: `cells/suprema.py:152-156`: a root plus a positive number.* No upper limit is needed, see (K2) under "Why". For symmetric matrices nothing is needed.
- After the barrier (line 104) every thread sees what the others have written into the shared memory. *Specification: `Common/Assumptions.md`, section 3.*
- If several threads write the same number 1 into one place, the place holds 1 at the end. *Specification: `Common/Assumptions.md`, section 8, L17; an argument from the PTX documents 12.6 to 13.0, chapter 8.* All writers write the same 64 bits. (In C++ such a race counts as undefined; the argument is about the compiled program.)

**Concludes.** Only the result array is written. No fault word is touched.
- *First pass (mode 0).* Two numbers for each block: a proposal for the largest value (for a norm: its square) and one for minus the smallest. Nothing is claimed about them.
- *Second pass (mode 1).* The first entry becomes 1 if some sample fails. Otherwise the array stays as it was. The second entry is never written.

Let g(x,a,b) be the exact sum: Re Σ_h V(x,h,·)e^{2πi(n_h a/N1 + l_h b/N2)} for a real field, Σ_h V(x,h,·)e^{2πi n_h a/N1} for a complex field. Let g' be what the kernel computes. h and ρ stand for the high word and the radius of the ball of V(x,h,c).

1. **(K1)** If the number err of `sampled_bound` (`cells/suprema.py:142-145`) is finite, then for each component c
|g'_c − g_c| ≤ (1+2⁻²⁹)·Σ_h((4n+3G+16)u|h|₁ + 2ρ) + 10⁻³⁰⁰.
2. **(K2)** If the second pass leaves a zero, then at every sample (all x, 0 ≤ a < N1, 0 ≤ b < N2):
   - vector or matrix, real or complex: |g'| ≤ U₁(1+1000u) + 10⁻¹⁵⁰ (length of the vector, operator norm of the matrix);
   - symmetric: L₁ − t ≤ v·g''v ≤ U₁ + t for unit vectors v, with t = 500u(|U₁|+|L₁|) + 10⁻¹⁵⁰. Here g'' is the symmetric matrix from the upper triangle of g'.
3. If a tested component of g' is infinite or "not a number" at some sample, the second pass does not leave a zero. For the symmetric shape the three components below the diagonal are not looked at, and (K2) does not speak of them.

*Branches.* The five kinds (vector, matrix, symmetric; real) and (vector, matrix; complex) are all covered. Symmetric and complex together is never started (`sampled_bound_launch`).

**Computes.**
- *Sum over n.* For each group j, component c and angle a: z_j = Σ h·w₁(h,a) over the harmonics of the group. Real and imaginary part are chains of fused operations, two for each harmonic, starting from 0.
- *Sum over l.* Real field: g'_c = Σ_j Re(z_j w₂(j,b)), a chain of 2G fused operations. Complex field: g' = z₁; the second table is not used.
- *Test, vector.* The rounded sum of the squares of the real and imaginary parts is < RN(U₁²).
- *Test, symmetric.* `hermitian_positive` for g'' − L₁ and for U₁ − g'', with rounded differences on the diagonal.
- *Test, matrix.* `hermitian_positive` for RN(U₁²) − M, where M is the rounded upper triangle of g'\*g'.
- *First pass.* The same squares, or the formula of `eigen_range`.

**Why.** *Coverage.* In the first loop thread k takes the numbers k, k+128, … below 16·G·(3 or 9), and in the second those below n_a·N2, where n_a = min(16, N1 − a₀). So each sample is tested by exactly one thread. A failed test stays noted, since the answers are joined by "and".
*(K1).* A dropped low word costs 2u|h|, the two angles 2u|h|, the first chain 2√2·n·u|h|, the second 2G·u|h|. The sum of the factors is below 4n+3G+16. Terms of second order are below 2⁻³⁰ of this, since nu < 2⁻³³. If err is finite, then Σ|h|₁ < 10¹⁷⁰, so nothing overflows. *In the Lean file* the theorem takes, in place of "err is finite", what is used of it: for this point and component all high words and radii are finite and Σ|h|₁ ≤ 10¹⁷⁰. That a finite err gives this is `sampled_bound.moderate_of_finite_error` in `cells/suprema.lean`.
*(K2).* Each entry of M has an error of at most 12u·|g'_r||g'_s| + 20h₀, where g'_r is the r-th column of g', and the trace of M is at most 3.04·U₁². With `hermitian_positive` this gives |g'|² ≤ U₁²(1+40u) + 10⁻³⁰⁰. For a symmetric matrix the differences on the diagonal lose at most u(1+2u)(|U₁|+|L₁|) each, and the term with Y is far smaller; so t = 10u(|U₁|+|L₁|) would be enough. A vector loses less than 8u·|g'|². If U₁² overflows, a matrix fails, because `hermitian_positive` does not accept an infinite number. A vector passes only if the rounded sum of its squares is finite, and then the bound is true, since U₁² ≥ (1−u)·2¹⁰²⁴.
*(3).* A chain never becomes finite again once a partial sum is not finite. In the vector test the sum is then infinite or "not a number", and "<" is false. In the matrix test each of the 9 components enters a diagonal entry of M, and `hermitian_positive` concludes that its inputs are finite. ∎

**Used by.** `launch_shape` (line 191), and through it `sampled_bound_launch` (lines 205-215), called at `cells/suprema.py:130`. The work runs on the current stream. A failure after the start raises an error when the result is copied to the host (`cells/suprema.py:156`; *specification: `Common/Assumptions.md`, section 8, N3; documents of CUDA and source of PyTorch 2.9.1*).

**Open.** Nothing.

## `sampled_bound_launch` (lines 197-218)

This is the function that Python calls. It has a section because it supplies "every point and every angle is visited" and "the program fits the shape".

It starts `sampled_extremes` on a grid of n_points × ⌈N1/16⌉ blocks, each with 128 threads and shared memory for 16·G·(3 or 9) complex numbers. So each pair (x,a) with 0 ≤ x < n_points and 0 ≤ a < N1 belongs to exactly one block. The shape and the kind of field choose the template with the same two numbers. All other arguments are handed on unchanged. The output is 0 if the start succeeded. It is an error number of CUDA otherwise, and −1 for shapes other than 0, 1, 2, for a kind other than 0, 1, and for symmetric with complex; then nothing is started.
*Assumptions.* n_points, N1, G ≥ 1 (*caller* `cells/suprema.py:130-137`; the number of points is a square ≥ 16, the rest as in the section above). N1 + 15 fits into 32 bits (*caller:* the page of `cells/suprema.py`). A grid or a shared memory that is too large gives an error at the start (*specification, CUDA*). The largest shared memory is 16·16·9·16 + 2·128·8 = 38912 bytes, and the cards allow at least 48 kB.
*What the caller uses.* The answer must be 0: *test* `cells/suprema.py:138`. An error left over from earlier work would also stop the run; this is on the safe side (*specification: `Common/Assumptions.md`, section 8, N2*).

## Other functions

| function | lines | class | remark |
|---|---|---|---|
| `modulus_sq` | 15 | part | \|e\|² with three roundings; in `hermitian_positive` and `eigen_range` |
| `modulus_l1` | 17 | part | \|Re e\|+\|Im e\| with one rounding; in `hermitian_positive` |
| `as_complex` | 19 | part | a real number as a complex one, exact; in `sampled_extremes` |
| `eigen_range` | 47-64 | proposal | smallest and largest eigenvalue by the formula with cosines, first pass only; the second pass decides (`cells/suprema.py:156`) |
| `launch_shape` | 186-195 | part | starts one template and returns the error number of CUDA; in `sampled_bound_launch` |
