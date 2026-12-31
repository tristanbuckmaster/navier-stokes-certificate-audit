# arith/kernels/short_products.cuh

Products A·B and A*·B of matrices whose entries are balls (a number with an error bound), on the graphics card, for fewer than 2^20 terms in each sum.
The terms are read twice. The first pass adds up sizes and radii, rounded upwards; this gives the radius and a grid. The second pass adds the products to a large number on this grid, so that nearly all additions are exact.
One function does the work, `tile_product`. Two kernels (programs that are started from Python) start it: one for many tiles, one for few tiles and long sums.
The results go to `short_product` and `short_product_batch` in `arith/balls.py`, and from there to the small and middle-sized products of `cells/`.
The file tests nothing and has no access to the fault word. If numbers get too large or are not finite, the radius is +∞ or NaN ("not a number") and nothing is claimed.
**Words.** u, η, RN, RU and "encloses" are as in `Audit/Common/Words.md`. "P" (finite and ≥ 0, or +∞, or NaN), (B1) and (F4) are explained on the page `balls.md` in this folder. "N1", "N2" are entries of `Audit/Common/Assumptions.md`, section 8. The loss λ of very small products (`Words.md`, section 3) is paid by 2^-1000 in each radius that is not 0.
**Time.** A call only starts a kernel. It runs later, in order, on the stream of the caller. "After the call" means: when this work is done.

## `tile_product` (lines 100-310)

**Notation.** There are `count` products, numbered z. A_z has M = `nrow` rows and K = `depth` columns, B_z has K rows and N = `ncol` columns. The wanted number is Z_ij = Σ_k a_ik·b_kj, k = 0 … K−1. The ball of a_ik is read at place z·`a_zs` + i·`a_rs` + k·`a_ks`, that of b_kj at z·`b_zs` + k·`b_ks` + j·`b_cs`. If `conj_a` is set and A is complex, a_ik is the conjugate of the stored number; the caller then exchanges the two steps `a_rs` and `a_ks`, and Z is an entry of A*·B.

**Assumes.**
1. 0 ≤ K < 2^20. *Test: `arith/balls.py:1082` for one product, `:1114-1115` for a batch.* K = 0 is allowed.
2. M ≥ 1, N ≥ 1, `count` ≥ 1. *Test: `arith/balls.py:1089`, `:1117`; otherwise no kernel is started.*
3. M ≤ 2^31 − 16, because row numbers have 32 bits. *Memory:* for larger M the left factor and the result take at least 8·2^31 + 24·2^31 = 6.9·10^10 bytes (real, K = N = 1), for a batch 16·2^31 + 40·2^31 = 1.2·10^11. The cards of the certified run have 1.5·10^11 bytes (143,771 MiB), so memory alone does not exclude these sizes. But then K < 64, because 64 columns would take 1.1·10^12 bytes; and for K < 64 the sum M + 15 at `arith/balls.py:967` leaves the range of 32 bits, the number of blocks is out of range, and the card refuses the start (by reading). From 2^32 on Python would hand over only the last 32 bits of M, without an error; there left factor and result need at least 32·2^32 = 1.4·10^11 bytes, and for K = 0 the result alone 24·2^32 = 1.0·10^11. Both would fit on those cards. No call of the certified run has 2^32 rows with K ≥ 1 (`LIMITS.md`, row 41). `short_product` and `short_product_batch` are called 14 times, on 12 lines (listed from the syntax tree). `orbit/box.py:230` uses the direct kernel, which tests M < 262144. The others work on matrices of the cells, most of them through `mm` and `hm` (at `cells/suprema.py:223-224` the number of rows is the number of nodes in one direction). These matrices store high word, low word and radius, each entry in its own place (`arith/backends.py:213, 218, 328-332, 336`; only the batch axis is ever repeated without memory, `cells/block_leaves.py:430`). The balls with a high word only that the cells build are square, diagonals of square matrices, or of size 1×1 in a batch (`cells/elimination.py:273, 288, 322, 450, 514`). So for K ≥ 1 and M ≥ 2^32 left factor and result would need at least 48·2^32 = 2.1·10^11 bytes, more than a card of the certified run has (*fact of the certified run*: 143,771 MiB). By the same count, for K ≥ 1 and 2^31 − 15 ≤ M the only case that fits is K = N = 1. **[warning]** For K = 0 and 2^32 rows or more no count excludes it (`LIMITS.md`, row 41). Column numbers and places in memory have 64 bits.
4. Each stored ball belongs to its matrix entry (before the conjugation) in this sense, which is weaker than "encloses": the radius is in P; and if radius and high words are finite, then for each part the low word is finite, |l| ≤ 2u|h|, and the distance of the entry from the midpoint is at most the radius. A missing low word or radius counts as 0. The entry of a real factor (one that is stored as a real array) is a real number.
   *Caller: `short_product` and `short_product_batch`, whose sections on `Audit/arith/balls.md` take "A and B enclose the exact matrices" from their own callers: `arith/backends.py:296, 308`; `cells/block_zero.py:228, 238`; `cells/block_leaves.py:431`; `cells/cell_form.py:908`; `cells/elimination.py:278, 517, 518, 523, 524`. "Encloses" implies the condition here: |l| ≤ 2u|h| by (B1). For two-pass products this is enough (`Words.md`, section 2).*
   *Test, for the low words only: `arith/balls.py:1018`. If |l| ≤ 2u|h| fails, also through NaN, bit 32 of the fault word is set (`:1020`). It is read before a result is used outside the unit of work: `cells/block_leaves.py:377, 435`, `cells/block_zero.py:423, 476`, `cells/elimination.py:203, 249`; for the products of `cells/suprema.py:223, 224` at `:249, 268` there; for the matrices that `count/geometry_stage.py:53` asks for at `:61` there. For the maps of the skeleton (`cells/block_zero.py:217`, `cells/block_leaves.py:429`) this is the test that counts.* No line here tests the radius.
5. All places read lie in the arrays, and the three parts of a ball stand at the same place, counted in entries. *Test: the inner lengths agree (`arith/balls.py:1082, 1114`); the three parts have one layout (`:259-265`; for a result of `short_product` by construction, `:1086-1088`).* The kernel reads the bare memory. So the words must be stored in 64 bits, and no part may carry a mark "to be conjugated later" or "sign to be changed later". *Test for h: `:257-258`. A complex l with the first mark stops the call at `:1017`. The rest: caller, section `Ball.leaf` on the page of `arith/balls.py`.* Rows and columns beyond the end are replaced by the last one for reading (lines 129, 132).
6. The output arrays have count·M·N places and share no memory with each other or with the input. *Caller: new arrays, `arith/balls.py:1086-1088`, `:1116`.*
7. The input does not change between the two passes. *Caller: the kernel runs on the current stream (`arith/balls.py:75-76, 1094, 1122`), and so does all work that writes such arrays. The only other stream in `cells/` copies finished matrices to the host (`cells/block_leaves.py:277`); `cells/suprema.py` and `count/geometry_stage.py` have none. Memory that is freed in Python while the kernel still waits is given out again only to later work on the same stream (specification: N1).*
8. A block has 128 threads, that is, four groups of 32, and the block numbers run over the grid of the calling kernel. *Caller: lines 322 and 336, see the two sections below.*
9. The rounded operations, the vote of 32 threads (201), the barrier (268) and the memory shared by a block. *Specification: IEEE 754 and CUDA. The compiler does not merge a product and a sum: flag at `arith/build.py:23`; that it was in force: contract of `compile_source`, `Audit/arith/build.md`.*

**Concludes.** Outputs: the places (z·M+i)·N + j of the three arrays `o_h`, `o_l`, `orad`, for the entries (i, j) of this thread; for a complex result the words stand at twice this place and the next one. In the split form only the threads of group 0 write them; groups 1 to 3 hand their partial results over in the memory shared by the block, which nobody reads after the kernel. There is no returned value, no report, and nothing else is written. For each entry written:
1. The radius r is in P. So it is never negative and never −∞.
2. (h, l, r) encloses Z_ij.
3. If r is finite, then all words are finite, |l| ≤ u|h| in each part, and |h| < 2^1019. (So here, unlike in `ball_mul`, a finite radius does mean a finite high word. `cells/block_zero.py:243` needs it.)
4. If r is finite, then all words and radii of a_ik and b_kj, k = 0 … K−1, are finite, **in both factors, also next to an exact 0**. The tests |L·X·L* − I| < small rest on this (`cells/band_closing.py:48`, `cells/elimination.py:278`).
5. r = 0 only if in each term a_ik or b_kj is exactly 0; then the result is (0, 0, 0). This includes K = 0.
6. For the call of `sum_exact_ordered` in lines 230 and 232: if the radius of this sum is finite (in the split form: of this part), the modulus of the second number is never larger than that of the first.
7. For the call of `ball_add_CC` in line 280: each of the four partial results encloses its part of the sum over k, and conclusions 1 to 6 hold for it.

*Not claimed:* that A*·A is stored as an exactly Hermitian matrix. The two factors enter the low word in a fixed order. For one third of 20,000 random pairs with K = 1 the entries (i, j) and (j, i) had different low words (own simulation).

*Covered:* real and complex factors in all four combinations, both values of `conj_a` (without effect for real A), and the two forms that are compiled. *Whole form* (336): 4 rows and 2 columns for each thread, one sum over all k, radius stored first. *Split form* (322): 2 rows, 1 column, the sum cut into four parts, everything stored at the end. No other values of `RT`, `CT`, `SPLIT_K`, `RADIUS_FIRST` occur.

**Computes.** Z_ij, for n terms (n = K, or the terms of one part in the split form).
- *First pass* (142-161, `load_size`). m = |h|, or RU(|Re h|+|Im h|); m⁺ = `mid_bound`(m) ≥ (1+2u)m. Starting from 0, for each k:
  μ ← RU(m_a·m_b + μ), ϱ ← RU(m_a⁺·r_b + RU(r_a·RU(m_b⁺ + r_b) + ϱ)).
- *Grid* (`grid_exponent_uncapped`, `grid_sigma`). E is the exponent field of μ: 2^(E−1023) ≤ μ < 2^(E−1022) for 1 ≤ E ≤ 2046; E = 0 for μ < 2^-1022; E = 2047 for +∞ and NaN. e = max(E+2, 173) and σ = 2^(min(e, 2040) − 1023). So for e ≤ 2040: 2μ < σ, and 2^-850 ≤ σ ≤ 2^1017.
- *Radius* (`grid_error_factor`, `entry_radius`). c = (w·n + 1)·2^-106 with w = 36 if both factors are real, 72 if one is complex, 144 if both are. This is exact, since w·n + 1 < 2^28.
  r = 0 if μ = ϱ = 0. Otherwise r = +∞ if e > 2040, that is, if μ ≥ 2^1016 or μ is not finite. Otherwise r = RU(RU(σ'·c + ϱ) + 2^-1000), with σ' = 0 if μ = 0 and σ' = σ if not.
- *Second pass* (191-234, `load_parts`, `grid_fma`). For each part of the result S = 3σ/2, G = 0. A term gives one product of real parts, or two if both factors are complex; a minus sign is exact. For a product of the pairs (a, a') and (b, b'):
  S' = RN(ab + S), d = RN(S' − S), G' = RN(G + RN(a'b + RN(ab' + RN(ab − d)))).
  The product a'b' is left out. After at most 8 products (S, G) becomes `sum_exact_ordered`(S, G). A term is skipped if the high words of a are 0, or those of b in all columns of the thread group (64 in the whole form, 32 in the split form).
- *End* (243-245): (h, l) = `sum_exact`(RN(S − 3σ/2), G). In a real result the imaginary part is not stored.
- *Split form* (117-121, 253-282): with s = 8·⌈K/32⌉ the four groups take the terms k from ws to (w+1)s, w = 0 … 3, cut at K. Each group has its own μ, ϱ, σ, r. Group 0 adds the other three results with `ball_add_CC` (`balls.md`); a result with high words 0 and radius 0 is left out.

*Example that satisfies all assumptions:* count = M = N = K = 1, real, both balls (1, 0, 0). Then μ = 1, σ = 4, S goes from 6 to 7, and the result is (1, 0, r) with r slightly above 148·2^-106.

**Why.** Steps 1 to 6 treat one entry and one sum over n terms: the whole sum, or one of the four parts of the split form. Step 7 joins the parts. (R1), (R3) are facts of the page `exact_arith.md`, (F1), (F4) of the page `balls.md`. All statements hold also for n = 0.

*Step 1, the radius (conclusions 1 and 4).* All sizes and radii are in P, and σ, c are finite and positive. So μ, ϱ and r are in P by (F4). Let r be finite from now on. Then μ and ϱ are finite: for μ = +∞ or NaN the exponent field is 2047, so e = 2049 and r = +∞; and if ϱ is not finite, it is not 0 and enters the sum for r, which is then not finite. By (F4) every m_a, r_a, m_b, r_b that went in is finite. The first pass leaves out no term, and 0·∞ = NaN, so this holds next to an exact 0 too. A finite m means finite high words; then the low words are finite by item 4. This is conclusion 4.
For a stored ball write a° for its midpoint. By item 4, |l| ≤ 2u|h| in each part, so |a°| ≤ (1+2u)m_a ≤ m_a⁺, and if m_a = 0, all words are 0. The conjugate has the same sizes and the conjugate midpoint.

*Step 2, the balls against their midpoints.* a·b − a°b° = a°(b−b°) + (a−a°)b° + (a−a°)(b−b°), so
 |Σ_k a_ik·b_kj − Σ_k a_ik°·b_kj°| ≤ Σ_k [m_a⁺·r_b + r_a·(m_b⁺ + r_b)] ≤ ϱ.

*Step 3, the case μ = 0.* By (F4) m_a·m_b = 0 in each term, so one of the two factors has only words 0. Then each product of words in the second pass is 0, S stays 3σ/2 and G stays 0, whether the term is skipped or not (so conclusion 6 is clear here). The result has the words 0, and Σ a°b° = 0. If also ϱ = 0, then r = 0, and by (F4) m_a⁺·r_b = 0 and r_a·(m_b⁺ + r_b) = 0 in each term. If m_a > 0, then m_b = 0 and r_b = 0, so b = 0. If m_a = 0, then r_a = 0 and a = 0, or m_b⁺ + r_b = 0 and b = 0. So each term has a factor that is exactly 0. If ϱ > 0, then r ≥ ϱ, and step 2 gives the enclosure. In all other cases r ≥ 2^-1000 > 0. This proves conclusion 5 for one sum.

*Step 4, the case μ > 0: setting.* Since r is finite, e ≤ 2040, so μ < σ/2 and 2^-850 ≤ σ ≤ 2^1017. Put v = uσ, a power of two ≥ 2^-903. The proof looks at one part of the result (real or imaginary). It gets n' real products p_i = a_i·b_i of high words, with low words a'_i, b'_i, in the order of the program; n' = 2n if both factors are complex, n' = n otherwise. So n' < 2^21. From (|x|+|y|)(|x'|+|y'|) ≥ |xx'| + |yy'| and the same with x', y' exchanged,
 Σ|p_i| ≤ Σ_k m_a·m_b ≤ μ < σ/2.
With q_i = a'_i·b_i + a_i·b'_i we have |q_i| ≤ 4u|p_i|, so Σ|q_i| < 2v and each |a_i·b'_i|, |a'_i·b_i| < v. Also |a'_i·b'_i| ≤ 4u²|p_i| < 2uv.
A skipped term does no harm: there all high words of a, or those of b in this thread, are 0, so the low words are 0 too, and the term adds 0 to each sum. The vote of the 32 threads (201) can only cause fewer skips. All 32 threads take part in it, because the bounds of k and the test at 122 are the same for a whole group.

*Step 5, one product.* **Claim.** After s products, before or after a call of `sum_exact_ordered`:
> (i) S is a multiple of v, and |S + G − 3σ/2 − Σ_{i≤s}(p_i + q_i)| ≤ 21s·uv ≤ v.
> (ii) |G| ≤ 21v, and |G| ≤ 2v directly after a call of `sum_exact_ordered`.
> (iii) |S − 3σ/2| ≤ σ/2 + 24v.

(iii) follows from (i) and (ii): 21v + v + Σ|p_i| + Σ|q_i| < σ/2 + 24v. The second bound in (i) holds because 21·2^21·u < 1. At the start S = 3σ/2, which is exact, and G = 0.
Let the claim hold after s products, and let the next one be p = ab with low words a', b'.
- x = p + S. As in (iii), with |p| added to the other |p_i|, |x − 3σ/2| < σ/2 + 24v. So σ/2 < x < 4σ. By (R3) S' = RN(x) is a multiple of v. By (F1) ρ = x − S' has |ρ| ≤ 2v.
- d = S' − S is a multiple of v and |d| ≤ |p| + 2v < σ = 2^53·v. So it is exact by (R1), and p − d = ρ.
- By (F1), which covers very small numbers too:
 e₁ = RN(p − d): |ρ| ≤ 2v, so the error is ≤ uv, and |e₁| ≤ 2v.
 e₂ = RN(a·b' + e₁): the argument is ≤ 3v < 4v, so the error is ≤ 2uv, and |e₂| ≤ 3v.
 e₃ = RN(a'·b + e₂): the argument is ≤ 4v, so the error is ≤ 2uv.
 So e₃ = ρ + a·b' + a'·b + δ with |δ| ≤ 5uv.
- G' = RN(G + e₃). Between two calls of `sum_exact_ordered` there are at most 8 products for this part: 4 terms with 2 products, or 8 terms with 1. So |G + e₃| ≤ 2v + 8·2v + Σ|q_i| + 8·21uv < 20v + 168uv < 21v. This is < 32v, so the error is ≤ 16uv. As 21v is a double, |G'| ≤ 21v. This is (ii).
- S' + G' = S + p − ρ + G + e₃ + (error ≤ 16uv) = S + G + p + q + (error ≤ 21uv). This is (i).

*The call of `sum_exact_ordered`.* By (iii) S ≥ σ − 24v > 21v ≥ |G|. This is **conclusion 6**, and it is what that function assumes. All numbers are finite and far below 2^1023, so it gives S* + G* = S + G exactly with S* = RN(S+G). By (i), |S + G − 3σ/2| < σ/2 + 3v. So S + G lies between σ/2 and 4σ, S* is a multiple of v by (R3), and |G*| ≤ 2v by (F1). The claim holds again.

*Step 6, the end of one sum (conclusions 2 and 3).* S − 3σ/2 is a multiple of v of modulus ≤ σ/2 + 24v < σ, so it is exact by (R1). `sum_exact` then gives finite words with h + l = S + G − 3σ/2 and |l| ≤ u|h|. Here |S + G − 3σ/2| < σ/2 + 3v, and σ/2 + 4v is a double, so |h| ≤ σ/2 + 4v < 0.51·2^1017.
The part of Σ a°b° is Σ(p_i + q_i + a'_i·b'_i). By (i) and step 4 it differs from h + l by at most 21n'·uv + 2n'·uv = 23n'·u²σ. For both parts together:

| factors | n' | parts | error ≤ | w·n·u²σ |
|---|---|---|---|---|
| both real | n | 1 | 23n·u²σ | 36n·u²σ |
| one complex | n | 2 | √2·23n·u²σ < 33n·u²σ | 72n·u²σ |
| both complex | 2n | 2 | √2·46n·u²σ < 66n·u²σ | 144n·u²σ |

c = (w·n + 1)·u² is exact, and r ≥ σ·c + ϱ. So with step 2 the distance of the sum from h + l is ≤ σ·c + ϱ ≤ r. The low words are small in the narrow sense |l| ≤ u|h|. So the ball encloses the sum. In the whole form this proves conclusions 1 to 6.

*Step 7, the split form.* With s = 8·⌈K/32⌉ we have 4s ≥ K, so the four ranges cover 0 … K−1 once, and each has fewer than 2^20 terms. All four groups leave at line 122 together or not at all, since `row0` is the same. Each place of the shared memory is written by one thread before the barrier (268) and only read afterwards. So group 0 gets the four balls of its thread number, each as in steps 1 to 6 (conclusion 7; in a real result the imaginary words are 0).
A ball that is left out has high words 0 and radius 0, so by steps 3 and 6 its low words are 0 and its sum is exactly 0. The others are added by `ball_add_CC`. Its conclusion 1 gives conclusion 1 here; and if the last radius is finite, all four radii are finite, so conclusion 4 holds for all k. Its conclusion 3 gives conclusion 2.
*Conclusion 3:* let r be finite. The high words of the four balls are < 0.51·2^1017, so all numbers inside `pair_sum` stay below 2^1020. Hence every `sum_exact` there gives finite numbers (its conclusion 3), and `pair_sum`, 2, gives |l| ≤ u|h| and an error ≤ 4u²·2^1020 for each sum. So at the end |h| ≤ (1+2u)|h + l| ≤ (1+2u)(4·0.52·2^1017 + 12u²·2^1020) < 2^1019.
*Conclusion 5:* r = 0 needs, by (F4), that all added radii and the radius of group 0 are 0. Then by steps 3 and 6 the words of all four balls are 0 and each term has a factor that is exactly 0. A ball with words 0 and radius 0 is left out, so (0, 0, 0) is stored.

*Storing.* Lines 178-188 and 284-309 write at the place (z·M+i)·N + j only if i < M and j < N; there the replaced row and column numbers (129, 132) are the true ones. In the whole form the radius stored first is the same number r. ∎

*A trial, not a proof:* 4000 random sums in exact fractions, many with μ close to σ/2, gave at most |G| = 6.3v, and a total error of at most 4.7u²σ times the number of products.

**Used by.** `short_product_two_pass` (322), `short_product_staged` (336).

**Open.** Nothing.

## `short_product_two_pass` (lines 315-324)

The kernel for few tiles and long sums. (The other kernel makes two passes as well.)

**Assumes.**
- Items 1 to 7 and 9 of `tile_product`, with the suppliers named there.
- Blocks of 128 threads on a grid of ⌈M/2⌉ × ⌈N/32⌉ × `count` blocks. *Caller: `arith/balls.py:968, 977-978`. It takes this kernel only if K ≥ 64 and ⌈M/16⌉·⌈N/64⌉·`count` < 200 (`:972`).* So M ≤ 3184, N ≤ 12736, count ≤ 199, and the grid is far inside the limits of the card (65535 blocks in the second and third direction).
- If the card refuses the start, the call reports it. *Specification: N2; test: `arith/balls.py:981` with `:1095`, `:1123`.*

**Concludes.** Outputs: the three arrays of `count` matrices M × N, nothing else. After the call each place has been written exactly once. Entry (z, i, j) encloses the entry (i, j) of A_z·B_z, or of A_z*·B_z if `conj_a` is set, with conclusions 1 to 5 of `tile_product`. All four combinations of real and complex are compiled (`arith/balls.py:991-995`).

**Computes.** `tile_product` in the split form.

**Why.** Each i < M is 2x + t with one x < ⌈M/2⌉ and t = 0 or 1. Each j < N is 32y + q with one y < ⌈N/32⌉ and one q < 32. The four groups of a block have the same rows and columns; only group 0 writes. So each (z, i, j) belongs to exactly one thread, and (z·M+i)·N + j determines (z, i, j), because i < M and j < N. The parts of the sum: s = 8·⌈K/32⌉ ≥ K/4, so the four ranges cover 0 … K−1 once. The rest is the contract of `tile_product`. ∎

**Used by.** The text `two_pass_product` in `arith/balls.py:978`, started by `short_product` (`:1090`) and `short_product_batch` (`:1118`). A single product with more than 2,000,000 columns goes to another kernel (`:1083-1084`), `short_product_direct` on the page `balls.md`.

**Open.** Nothing.

## `short_product_staged` (lines 329-338)

The kernel for many tiles, or for sums with fewer than 64 terms.

**Assumes.**
- Items 1 to 7 and 9 of `tile_product`, with the suppliers named there.
- Blocks of 128 threads on a grid of ⌈M/16⌉ × ⌈N/64⌉ × `count` blocks. *Caller: `arith/balls.py:967, 973-974`.*
- ⌈N/64⌉ ≤ 65535 and `count` ≤ 65535, the limits of the card. *Test: `arith/balls.py:969` returns −1, and `:1095`, `:1123` stop; `:1115` for `count`, which is 1 for a single product (`:1091`).* ⌈M/16⌉ is at most 2^27; allowed are 2^31 − 1.
- If the card refuses the start, the call reports it. *As in `short_product_two_pass`.*

**Concludes.** As `short_product_two_pass`. The radius of an entry is stored before its words (178-188). Nobody sees this moment: all readers come later on the same stream.

**Computes.** `tile_product` in the whole form.

**Why.** Each i < M is 16x + 4w + t with one x < ⌈M/16⌉, one group w < 4 and one t < 4. Each j < N is 64y + 32t' + q with one y < ⌈N/64⌉, t' = 0 or 1, one q < 32. So each (z, i, j) belongs to exactly one thread and one place of its tile, and the places in memory differ as above. A group whose first row is not below M leaves at once (122); it has no entry to write. The rest is the contract of `tile_product`. ∎

**Used by.** The text `two_pass_product` in `arith/balls.py:974`, started by `short_product` (`:1090`, up to 2,000,000 columns) and `short_product_batch` (`:1118`).

**Open.** Nothing.

## Other functions

All are parts of `tile_product`; no other function calls them. They are described there under *Computes*.

| name | lines | class | what it does |
|---|---|---|---|
| `load_size` | 24-31 | part | m and the radius of one stored entry; m is rounded upwards |
| `load_parts` | 34-49 | part | the four words of one stored entry (type `EntryParts`, 18-20); no rounding |
| `grid_fma` | 53-59 | part | adds one product of two pairs to (S, G) |
| `grid_exponent_uncapped` | 62-66 | part | the exponent e, from the bits of μ; no rounding |
| `grid_sigma` | 69-72 | part | σ = 2^(min(e, 2040) − 1023), made from its bits |
| `grid_error_factor` | 77-82 | part | the constant c; exact for n < 2^20 |
| `entry_radius` | 85-92 | part | the radius r from μ, ϱ, e, σ, c |
