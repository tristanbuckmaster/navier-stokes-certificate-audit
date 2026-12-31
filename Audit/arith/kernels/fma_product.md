# arith/kernels/fma_product.cu

The kernels form products of matrices of doubles, real or complex, for a whole list of pairs (A_b, B_b). Each entry Σ_k x_k·y_k is cut into P pieces of L terms. One kernel computes each piece as a chain of fused multiply-adds, a second one adds the pieces. The results go only to `arith/fma_products.py`, and from there to every `@` and `einsum` on the card in five stages.

**Numbers.** u = 2^(−53), η = 2^(−1074). RN is rounding to nearest. NaN is "not a number". M, N, K are the numbers of rows, columns and terms, n is the number of pairs of matrices. A line number without a file belongs to this file.

**The products of a part.** A real entry has one part with the products x_k·y_k. A complex entry with x_k = p_k + i·q_k and y_k = r_k + i·s_k has two parts: the real one with the products p_k·r_k and −q_k·s_k, the imaginary one with p_k·s_k and q_k·r_k. So a part has d products for each k: d = 1 for real, d = 2 for complex numbers. Real and imaginary part stand side by side in memory.

## `piece_chain` (lines 60-150)

**Assumes.**
- S = 4 or 8 for real numbers, S = 4 for complex ones. The grid has ⌈M/16S⌉·⌈N/16S⌉ blocks in the first direction and n·P in the second, each with 256 threads. *Caller: `launch_pieces`, lines 171-176; the forms at 195, 198, 201.*
- P, L ≥ 1. *Caller: `split_of_inner` in `arith/fma_products.py:47-61`, handed on at `arith/fma_products.py:120`.* That the pieces cover all K terms is not needed here, but in `fma_product`.
- The entry (b, m, k) of A lies at b·a₀ + m·a₁ + k·a₂, the entry (b, k, j) of B at b·b₀ + k·b₁ + j·b₂, counted in entries. *Caller: `arith/fma_products.py:117-119`, the steps that PyTorch gives for these two arrays.*
- Z has room for P·n·M·N entries and shares no memory with A and B. *Caller: `arith/fma_products.py:96, 112-114`, a new array.*
- 2·L·u ≤ 1/4. *Memory, as in `batched_product`: K < 2^50 there, and L ≤ K.*
- The fused operation rounds once, to nearest, and keeps very small results. The threads of a block share the memory at 72-73; what is written before a barrier is seen after it. *Specification: IEEE 754, CUDA.*

Nothing is assumed about the numbers in A and B.

**Concludes.** The only output is the array Z. For each p < P, b < n, m < M, j < N exactly one thread writes the place ((p·n + b)·M + m)·N + j, and no other place is written. Let I be the set of k with p·L ≤ k < min((p+1)·L, K), and l its size (l = 0 is allowed and gives 0). For each part w of the number written:
1. If w is finite, all x_k and y_k with k in I are finite, in both of their parts.
2. If w is finite, w = Σ t·θ_t + ε, summed over the d·l products t of this part with k in I, where (1−u)^(dl) ≤ θ_t ≤ (1+u)^(dl) and |ε| ≤ d·l·η.
3. If all these products t are ≥ 0, then w is ≥ 0, or +∞, or NaN.
4. Complex, and for each k in I q_k = 0 or s_k = 0: then 2 holds with l in place of dl, in the exponents and in the bound for ε.

Both kinds of numbers and both values of S are covered.

**Computes.** The exact object is Σ_{k in I} x_k·y_k. The steps: w = 0; then for k in I in growing order
- real: w ← RN(x_k·y_k + w);
- complex: w′ ← RN(p_k·r_k + w′), then w′ ← RN(−q_k·s_k + w′); w″ ← RN(p_k·s_k + w″), then w″ ← RN(q_k·r_k + w″).

After the end of a piece the block takes up to 15 more steps with x = y = 0. They do not change w.

One block computes a square of 16S × 16S entries, each thread S × S of them. In one round the block reads D terms (16 real or 8 complex) of its 16S rows and 16S columns into the shared memory, and then all threads take D steps.

**Why.** *Which numbers meet:* e = t + 256·l runs once through the D·16S places of the shared arrays, since the number of readings of a thread is D·16S/256 = 4, 8 or 2 without remainder. Place (q, i) gets the term k₀ + q of row r₀ + i or column c₀ + i; places outside get 0. Row u′ + 16i and column v′ + 16j of the square belong to thread 16u′ + v′ alone. The barriers at 114 and 121 stand before and after each writing, and all threads of a block pass the same number of them, since the number of rounds depends only on p.
*Rounding:* RN(t + w) = (t + w)(1 + δ) + ε₀ with |δ| ≤ u, |ε₀| ≤ η/2, if the result is finite. A result that is infinite or NaN stays so in all later steps, and an infinite or NaN factor makes such a result (also ∞·0). Each product passes at most dl steps, and (1+u)^(dl) ≤ 2. For 4: one of the two products of each k has a factor 0. If w is finite at the end, the other factor is finite, the product is 0, and RN(0 + w) = w: this step has no error. So only l steps of a part can round.

**Used by.** `launch_pieces` (174), from `fma_product` (195, 198, 201).

**Open.** Nothing.

## `sum_of_pieces` (lines 153-162)

**Assumes.**
- The first array holds P·len doubles, the second has room for len doubles, and they share no memory. *Caller: `arith/fma_products.py:112-114`: for P > 1 the array of the pieces is a new one. The length at line 205 counts the doubles of c·M·N entries, two for each complex entry.*
- P ≥ 1 and at least one block of 256 threads. *Caller: lines 204-207; len ≥ 1 by `arith/fma_products.py:97-98`.*
- The pieces are finished. *Specification: the kernels of one stream run in order; both start on the same stream (174, 208).*
- The addition rounds to nearest and keeps very small results. *Specification: IEEE 754, CUDA.*

**Concludes.** The only output is the second array. For each i < len let w_p be the number at p·len + i of the first array. The result s_i is written by exactly one thread.
1. If s_i is finite, all w_p are finite.
2. If s_i is finite, s_i = Σ_p w_p·θ_p with (1−u)^(P−1) ≤ θ_p ≤ (1+u)^(P−1). There is no absolute loss.
3. If each w_p is ≥ 0, or +∞, or NaN, the same is true of s_i.

**Computes.** Σ_p w_p by s = w_0, then s ← RN(s + w_p) for p = 1, …, P−1.

**Why.** A thread has the places i₀, i₀ + g, i₀ + 2g, … below len, where g is the number of threads and i₀ < g its own number. So each i is met once, for any number of blocks; the limit 2^20 at line 207 changes only the work of a thread. An addition of doubles whose result is below 2^(−1022) is exact, so it loses nothing.

**Used by.** `fma_product` (208).

**Open.** Nothing.

## `fma_product` (lines 182-212)

**Assumes.**
- n, M, N, K ≥ 1. *Caller: `arith/fma_products.py:97-100`; a group at `arith/fma_products.py:106-107` is never empty.*
- P, L ≥ 1 and (P−1)·L < K ≤ P·L. *Caller: `split_of_inner`, `arith/fma_products.py:102`.*
- There are fewer than 2^31 squares, and n·P ≤ 65535. *Caller: the test `arith/fma_products.py:56`, which counts the same squares, and `arith/fma_products.py:105-107`.* The first is needed because line 173 cuts the number to 32 bits without a test. More than 65535 would be refused by CUDA.
- `partial` has room for P·n·M·N entries and `out` for n·M·N; for P = 1 both are the same array, for P > 1 they share no memory; neither meets A or B. *Caller: `arith/fma_products.py:96, 110-114`; for P > 1 `partial` is a new array.*
- The places of the entries of A and B: as in `piece_chain`.
- (L + P)·2u ≤ 1/4. *Memory: K < 2^50, see `batched_product`; P ≤ 528.*
- The stream belongs to the current card. *Caller: `batched_product`, second item.*
- An error at a start is kept until the program asks for it; a later successful start does not delete it. *Specification: `Audit/Common/Assumptions.md`, section 8, N2; CUDA Programming Guide 12.6 to 13.0, "Error Checking".* It is needed because line 211 asks only once, after all starts.
- A block may use 33,024 bytes of shared memory (the largest case, S = 8). *Specification: CUDA.*

**Concludes.** Outputs: the returned integer, the array `out`, the array `partial`.
- If the integer is not 0, nothing is claimed. The caller then stops (`arith/fma_products.py:122`). It is also ≠ 0 if an older error of this library was still waiting; then a good product is refused, which is harmless.
- If it is 0, all kernels were started. When they have run, the entry (b, m, j) of `out` stands at (b·M + m)·N + j, and for each part z of it, with J = d·L + P − 1:
  1. if z is finite, all x_k and y_k, k = 1, …, K, are finite, in both of their parts;
  2. if z is finite, z = Σ t·θ_t + ε, summed over all d·K products t of this part, with (1−u)^J ≤ θ_t ≤ (1+u)^J and |ε| ≤ 2dKη;
  3. if all these t are ≥ 0, then z is ≥ 0, or +∞, or NaN;
  4. complex, and for each k q_k = 0 or s_k = 0: then 2 holds with J = L + P − 1 and |ε| ≤ 2Kη.
- For P > 1 `partial` holds the pieces; nobody reads them later.

Covered: complex (S = 4, the argument `sub` is not read), real with `sub` = 8, and real with any other `sub` (S = 4). `split_of_inner` gives only 4 and 8.

**Computes.** Σ_{k=1}^{K} x_k·y_k for each entry: P chains by `piece_chain`; for P > 1 their sum in the order p = 0, …, P−1 by `sum_of_pieces`.

**Why.** The sets I of the P pieces divide {1, …, K}. A product t has the factor θ of its chain, with at most d·L steps, times that of the sum, with P−1 steps; together at most J. The losses of the pieces add up to at most dKη, and the factors of the sum enlarge this at most by (1+u)^(P−1) ≤ 2. Point 4 follows in the same way from point 4 of `piece_chain`, with l in place of dl. For P = 1 the chain is written directly to `out`. If a kernel fails while it runs, a later copy or wait raises an error (`Audit/Common/Assumptions.md`, section 8, N3), so no number would reach the host.

**Used by.** `batched_product` (`arith/fma_products.py:115-121`), loaded at `arith/fma_products.py:67-68`.

**Open.** Nothing.

## Other functions

| function, lines | class | what it is |
|---|---|---|
| `RealEntry` 22-31: `zero` 25, `load` 26, `store` 27, `accumulate` 28-30 | part of `piece_chain` | the number 0; reads or writes one double, exact; one fused step |
| `ComplexEntry` 34-51: `zero` 37, `load` 38-40, `store` 41-44, `accumulate` 45-50 | part of `piece_chain` | the same for a complex number, two doubles side by side; four fused steps, two for each part |
| `read_step` 93-104, inside `piece_chain` | part of `piece_chain` | a thread reads its share of the next D terms; outside the matrix or the piece it takes 0 |
| `launch_pieces` 165-177 | part of `fma_product` | computes the grid and starts `piece_chain` with the right kind of number and S |

No function of this file is without a caller.
