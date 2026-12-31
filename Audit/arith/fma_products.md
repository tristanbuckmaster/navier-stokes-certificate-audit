# arith/fma_products.py

The file forms products of matrices of doubles on the card with its own kernel (`arith/kernels/fma_product.cu`). Each entry Σ_k x_k·y_k is a chain of fused multiply-adds, cut into at most 528 pieces that are added at the end. So the number of roundings is known.
In five stages the file puts these products in the place of PyTorch's own: `defect`, `second_model`, `defect_projected`, `adjoint`, `norms` (`driver/stages.py:70-72, 74, 75`). There every `@` and `einsum` on the card uses them. The callers take from this file only the bound (P) below and the remarks on it.

**Numbers.** u = 2^(−53), η = 2^(−1074), RN and the kinds of supplier are as in `Audit/Common/Words.md`. "L15", "N1" and the like are entries of `Audit/Common/Assumptions.md`, section 8. NaN is "not a number". ⌈x⌉ is rounding up to an integer. A line number without a file belongs to this file.

## `split_of_inner` (lines 47-61)

Exact, integers only. It cuts the K terms of a sum into P pieces of L terms. It assumes batch, rows, cols, K ≥ 1; *caller:* :97-100, the only call is :102. It returns (S, P, L).
- S = 8 for a real product with more than 64 rows and more than 64 columns, otherwise S = 4. One block of threads computes a square of 16S × 16S entries. The number of squares is below 2^31; *test* :56.
- P = 1 and L = K; or 2 ≤ P ≤ 528, K ≥ 512 and L is a multiple of 16. In both cases (P−1)·L < K ≤ P·L, so the pieces cover each term once and none is empty.
- **L + P − 1 ≤ K and 2L + P − 1 ≤ 2K.** This is what `batched_product` needs for (P).

*Why.* Let p be the number of pieces before the last step, 2 ≤ p ≤ K/256. Then L = 16·⌈K/(16p)⌉ < K/p + 16, and P = ⌈K/L⌉ ≤ p, since pL ≥ K. So L + P − 1 < K/p + p + 15. This is a convex function of p, so it is largest at an end: K/2 + 17 or K/256 + 271. Both are at most K for K ≥ 512. In the same way 2L + P − 1 < 2K/p + p + 31, at most K + 33 or K/256 + 543, both at most 2K. P ≥ 2, because L < K/2 + 16 < K. (A script tried the rule for every wanted number from 1 to 528 and about 4000 values of K for each: no exception.)

## `batched_product` (lines 80-123)

**Assumes.**
- A has the shape (n, M, K) and B the shape (n, K, N). Both hold doubles, or both hold complex numbers with double parts. Both lie on the same device. *Test: :82-91. If it fails, there is no result.* Nothing is assumed about the entries; they may be infinite or NaN.
- The device is the current card, and the current stream has the work that fills A and B. *Caller: PyTorch calls the function only for arrays on a card (`install`). The files of the five stages make their arrays on the current card (`orbit/cell_grid.py:29`; elsewhere the name "cuda" without a number), and they neither change the card nor open a second stream (a search in the 30 files that these stages import).* It is needed because :104 hands over the current stream of A's card; the standard stream has the number 0, and the kernel reads 0 as "standard stream of the current card".
- K < 2^50. *Memory: one factor is stored with K different numbers in a row or column, and 2^50 doubles are 2^53 bytes.* The longest sums have their own tests: `orbit/box.py:546` (K < 2·10^8), `orbit/box.py:718` (K < 5·10^7).
- `fma_product` keeps its contract (`arith/kernels/fma_product.md`). *What it asks for is supplied here:* sizes ≥ 1 by :97-100; fewer than 2^31 squares by the test :56; at most 65535 rows of blocks by :105-107; pieces that cover the sum by `split_of_inner`; the steps in memory by :119; room for the pieces, apart from A and B, by :96 and :112.
- The copies of A and B at :92-93 hold the numbers themselves, not a mark "conjugate" or "minus" (the kernel does not know such marks). A new array has no gaps. Memory that Python gives back (these copies, the array of the pieces) is reused only by later work on the same stream. *Specification: for the marks N19; for the memory N1; PyTorch for the new array.*

**Concludes.** Outputs: the returned new array Z of shape (n, M, N); at the first call also the stored kernels (`_library`). A and B are not changed, and no fault word is touched.
For one entry of Z let x_k be the numbers of the row of A and y_k those of the column of B, k = 1, …, K.

**(P), real.** If z is finite, then all x_k and y_k are finite, and

|z − Σ x_k·y_k| ≤ Ku/(1−Ku) · Σ |x_k·y_k| + 2Kη.

**(P), complex.** Let x_k = p_k + i·q_k and y_k = r_k + i·s_k. The two parts are treated alone. If the real part z′ is finite, then all p_k, q_k, r_k, s_k are finite, and

|z′ − Σ (p_k·r_k − q_k·s_k)| ≤ 2Ku/(1−2Ku) · Σ (|p_k·r_k| + |q_k·s_k|) + 4Kη.

The same holds for the imaginary part, with p_k·s_k + q_k·r_k.

**(P), complex times real.** If for each k one of the two imaginary parts q_k, s_k is 0, then K stands in place of 2K: each part has an error of at most Ku/(1−Ku) · Σ (…) + 2Kη, with the same sum. This is the case if one matrix is a real one, stored as complex (`defect/projected.py:632, 634`, `adjoint/adjoint_defect.py:480`).

- *Sign.* If all exact products that enter a part are ≥ 0, with their signs, this part is ≥ 0, or +∞, or NaN. Callers take square roots of such sums.
- *Not finite.* A factor that is infinite or NaN always gives a part that is not finite. So no such factor can go unseen, if the caller tests its result.
- *Exact zeros.* If every term of an entry has finite factors of which one is 0, the entry is 0 (`product_zero` in `Audit/Common/ZerosStay.lean`). K = 0 gives exact zeros (:99-100). Without entries (:97-98) there is nothing to claim.
- All branches are covered: real and complex, one piece or several, one group of matrices or several groups (:106).
- *Failure.* A launch that is refused stops the call (:122; *specification: N2*). A lack of memory at :96 or :112 raises an error, perhaps after some groups were started; Z is then given up. Only `with_memory_retry` (`adjoint/adjoint_defect.py:564-575`) catches this error; it is used at `adjoint/adjoint_defect.py:638, 646` and `adjoint/norms.py:315`. It begins the work on the cell again with new sums that are 0. A failed `require` of this file is caught nowhere in the five stages.

The term 2Kη is the price of very small products, a part of the loss λ (`Words.md`, section 3). No range monitor is on in these stages, so the callers must pay for it. Who does, stands in the table there. For the projected defect enough is paid on this data, by an estimate by hand; the two limits that it needs are not tested (`LIMITS.md`, rows 28 and 34). For the pairings and for the results of the stages `adjoint` and `norms` it is shown by hand that enough is paid. The table has no row for the stage `second_model`; there the summand 10⁻²⁹⁰ pays (`Audit/adjoint/second_model.md`, section `second_model_distance`). If they do, nothing about small numbers has to be assumed.

**Computes.** The exact object is Σ_k A[b,i,k]·B[b,k,j]. The steps, for one entry:
- For each piece p = 0, …, P−1: w = 0; then for k from p·L + 1 to the end of the piece, in this order: w ← RN(x_k·y_k + w). For complex numbers the real part takes two such steps for each k, first +p_k·r_k, then −q_k·s_k; the imaginary part first p_k·s_k, then q_k·r_k.
- The result is w for P = 1. Otherwise the P numbers are added in their order, with P−1 rounded additions.
- The n matrices are treated in groups of ⌊65535/P⌋, at least 124.

**Why.** By `fma_product` a finite part is z = Σ t·θ_t + ε. The sum runs over the products t of this part, (1−u)^J ≤ θ_t ≤ (1+u)^J, and |ε| ≤ 2Kη (complex 4Kη), with J = L+P−1 (complex 2L+P−1). By `split_of_inner` J ≤ K (complex 2K). So |θ_t − 1| ≤ Ju/(1−Ju), and this grows with J. For complex times real `fma_product` gives J = L+P−1 ≤ K and |ε| ≤ 2Kη. The groups at :106-122 fill each matrix of Z once: b₀ runs from 0 to n in steps of the group size, and x, y, z are the same part of A, B, Z.

**Used by.** `product` (:128). By `install` (:166) also the products of PyTorch with three or more axes: `defect/projected.py:632, 634, 716, 718, 743`, `adjoint/adjoint_defect.py:480, 481`.

**Open.** Nothing.

## `product` (lines 126-128)

**Assumes.** A is a matrix M × K, B a matrix K × N. *Test: :82-86 after an axis of length 1 is put in front; two arrays of another shape are refused.* The rest as in `batched_product`, with the same suppliers.

**Concludes.** One output: a matrix M × N whose entries satisfy (P). K = 0 gives zeros.

**Computes.** A·B, as `batched_product` with n = 1.

**Why.** The added axis and the choice of the first matrix only name the same numbers in another way. *Specification: PyTorch.*

**Used by.** `matrix_vector` (:133), `inner_product` (:138). By `install` (:165) the products of two matrices on the card: `orbit/box.py:49, 56, 523, 547, 756`; `adjoint/adjoint_defect.py:250, 253, 400, 401, 441`; `adjoint/norms.py:170, 171, 230`; `adjoint/second_model.py:199` (the first product); and `known_answer_fp64` (:185). At `adjoint/norms.py:171` and `adjoint/second_model.py:199` the first array has three axes; PyTorch first sees it as one matrix. If it took `bmm` instead, `batched_product` gives the same bound.

**Open.** Nothing.

## `matrix_vector` (lines 131-133)

**Assumes.** A is a matrix M × K, v a vector of length K. *Test: :82-86, through `product`.* The rest as in `batched_product`.

**Concludes.** One output: a vector of length M whose entries satisfy (P) with y_k = v_k.

**Computes.** A·v: v becomes a matrix with one column, and the one column of the product is returned.

**Why.** From `product` with N = 1.

**Used by.** By `install` (:167) the products of a matrix with a vector on the card: `orbit/suprema.py:117`, `adjoint/second_model.py:199` (the second product), `adjoint/second_model.py:200`. An array with three axes is first seen as one matrix by PyTorch.

**Open.** Nothing.

## `inner_product` (lines 136-138)

**Assumes.** v and w are vectors of the same length K. *Test: :82-86, through `product`.* The rest as in `batched_product`.

**Concludes.** One output: one number that satisfies (P) with x_k = v_k, y_k = w_k. **Nothing is conjugated**: it is Σ v_k·w_k also for complex vectors. The operator with conjugation, `vdot`, is refused (:37).

**Computes.** v becomes a row, w a column; the only entry of the product is returned.

**Why.** From `product` with M = N = 1.

**Used by.** By `install` (:168) the product of two vectors on the card. No such product was found in the five stages.

**Open.** Nothing.

## `install` (lines 158-175)

It has a contract because the bounds of five stages rest on it: they use (P) for each `@` and `einsum`.

**Assumes.**
- It runs in the process that forms the products, before the first one. *Caller: `driver/worker.py:189-191`, called at `driver/worker.py:355` before the work of the stage; the switch is set at `driver/stages.py:70-72, 74, 75`.* The helper processes of these stages (`orbit/tables.py:55`, used at `orbit/cell_grid.py:169`) compute tables on the host and form no product on the card.
- A function that is registered from Python for an operator of PyTorch and the key "CUDA" replaces the built-in one for all arrays on a card, as long as the registering object lives. *Specification: PyTorch, `torch.library`, N19.* The object is kept in `_state` until the process ends (:175).

**Concludes.** Outputs: the registrations and the entry "library" of `_state`. A second call does nothing (:161-162). For arrays on a card:
1. the operators `mm`, `bmm`, `mv`, `dot` are `product`, `batched_product`, `matrix_vector`, `inner_product`;
2. their forms with a given place for the result give the same numbers, copied to that place;
3. each of the 45 operators named at :22-38 (products with an added matrix, Cholesky, LU, QR, eigenvalues, Fourier transforms, …) raises an error;
4. **nothing is claimed about any other operator.** The list at :22-38 is not complete: convolutions, for example, are not in it. In the 30 files that the five stages import, the search found only `@` and `einsum` as matrix products made by PyTorch on the card. The products of balls and of whole numbers (`arith/balls.py`, `arith/residue_product.py`) run in the program's own kernels and are not touched. Sums over an axis after a product entry by entry, and 2-norms (`orbit/box.py:548-549`), are the library's own and belong to the pages of their callers.

Products on the host (NumPy) are not touched.

**Computes.** Nothing with numbers.

**Why.** 1 to 3 are the specification, applied to the names at :164-169 and :22-38. That `@` and `einsum` reach only these operators is L15.

*Which products reach the replaced operators.* Of the products, `@` and `einsum` use only the operations `mm`, `bmm`, `mv` and `dot`, besides products entry by entry and sums over one index: L15; source of PyTorch 2.9.1. The rest of this remark is about another version that did it differently. No test would show it: `known_answer_fp64` and `orbit/box.py:48-56` try sums that a library product gives in the same way. If a product took another way, one of two things happens. The operator is in the list, and the run stops. Or it is the library's product. For that one the standing assumption is "rounded products, added in some order" (`Assumptions.md`, section 5; for cuBLAS supported by trials only, P4), and for real factors this gives (P) too: a term then passes at most K roundings. For complex factors it gives (P), with 2K roundings, if the library uses the four real products. If it uses three, only the weaker bounds (C1) and (C2) in section 5 there hold: about √10·(3K+2)u in any order, or √10·(K+4)u for three whole products, for the modulus of the error, and none for one part against its own products. So the bounds of the callers with real factors do not depend on this point, as long as that assumption is accepted. The callers with complex factors (`defect/projected.py:634`, `adjoint/adjoint_defect.py:250, 401, 480`, `adjoint/norms.py:170`) do depend on it; their pages do not count the case that `@` misses the program's own product and the library uses three. A count by hand, by one reader only: *for three whole products* the allowances are enough at `defect/projected.py:634` (if one real matrix is applied after the other), `adjoint/adjoint_defect.py:250, 401` and `adjoint/norms.py:170` (0.84, 0.71, 0.90 and 0.72 of what is allowed). They are **not** enough at `adjoint/adjoint_defect.py:480`: there n = 48 pins are summed, (C2) needs 3(n+2)u = 150u, and the program allows (2n+12)u = 108u. *In any order* only `defect/projected.py:634` has room, under the same condition. This matters only if L15 is false and the library uses three products.

**Used by.** `driver/worker.py:191`. The products are listed under the four functions above.

**Open.** Nothing.

## Other functions

| function, lines | class | what it is |
|---|---|---|
| `_ceil_div` 43-44 | part of `split_of_inner` | ⌈a/b⌉ for integers, exact |
| `_library` 64-77 | glue | builds the kernel file once per process (*contract of `compile_source`, `Audit/arith/build.md`*) and states the types of its 19 arguments. They were compared with `arith/kernels/fma_product.cu:182-187`: same number, order and kinds |
| `_into`, `_into.with_out` 141-147 | glue | the form with a given place: first the whole product, then a change of size, then a copy. If the given array had another type, the copy would convert the numbers. No product in the five stages uses this form |
| `_refusal`, `_refusal.refuse` 150-155 | glue | a function that only raises an error; it is caught nowhere in the five stages |
| `known_answer_fp64` 178-189 | test of the machine | one complex product Z·Z\* with K = 2 and whole numbers near 2^26, compared with the exact value. A pass excludes single precision and a forgotten conjugation, for this one entry. It is no supplier of (P): products with separate rounding pass too. In the real part, with q = 2^26−1 and s = q−2, the last two steps are both rounded: 2q²+s² is odd and above 2^53. The two errors cancel, so the result is exact, but not the way to it (worked out with fractions). Called at `adjoint/adjoint_defect.py:586`, `adjoint/norms.py:264`, `adjoint/second_model.py:167`. The stage `ranges` reaches the first two through `prepare` (`defect/ranges.py:325-337`). It is not marked for the program's own products, so there the product is the library's; it is still only a test |
