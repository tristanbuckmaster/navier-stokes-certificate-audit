# cells/elimination.py

The matrix of a cell is a Hermitian quadratic form q in inner unknowns y, side unknowns z = (ξ, x, κ) and row multipliers u. This file eliminates y (infimum), then u (supremum) and, for uncoupled cells, ξ (infimum). It returns stored matrices that lie **below** the exact result. `cells/block_leaves.py` and `cells/block_zero.py` make the leaves of the count from them.

**Notation.** A line number without a file belongs to this file. u₀ = 2⁻⁵³, RN is rounding to nearest, RU upwards, M\* the adjoint, A ≤ B the order of Hermitian forms. "The ball (h, l, r) encloses x" and "small low word" are defined in `Audit/Common/Words.md`, section 2; the u there is u₀ here, since u is the vector of multipliers on this page. A *pair* is a ball matrix without radii. It stands for the Hermitian matrix with the stored lower triangle; its **upper triangle has no meaning**.

**(B), used everywhere.** The ball operations of `arith/backends.py` and `arith/balls.py` turn enclosures into an enclosure of the exact result, and an operand that claims nothing gives a result that claims nothing, if no fault is reported. *Suppliers: the pages of these two files. "No fault" is a test:* `raise_if_fault` *at :203, :249, `cells/block_leaves.py:377, 435`, `cells/block_zero.py:423`, always before a result is recorded.* All kernels run on the one current stream. The second stream of the process (`cells/block_leaves.py:277`) only copies to the host (:82-102 there). So no report is lost.

Four things that (B) needs from this file.

*Inner lengths:* the long way of a product does not test that they agree (`arith/backends.py:247-287`). Here they agree by construction: all factors at :176, :179, :214, :223, :280, :365, :366, :470, :479 and in the squares at :192, :233, :370-374 are cut from matrices of the same mode, or have the length of the same list of rows.

*Low words.* At four places a pair is used again as a ball with radius 0: :210, :223, :230 (from `form_below_ball`) and :541-543 (from `eliminate_front`). L at :290 is a computed ball whose radius is set to 0, and :321 takes the diagonal words of a ball without its radius. For all of them only |l| ≤ 2u₀|h| is known (*contracts of `form_below_ball` and `eliminate_front`, `Audit/arith/front.md`, and of `evaluate`, `Audit/arith/balls.md`*). So in the words of `Words.md` they do not "enclose". This is enough, because they enter only sums and products that need no small low word:
- The products with L, D and the strips of the pair (:214, :223, :278, :280, :365, :366, :517, :523) take the short way with two passes or the way with integers. The way with one pass is taken only if the right factor has more than 2,000,000 columns (`arith/balls.py:1083-1084`), and never at :278, :517, :523. Here the number of columns is at most the order of a matrix that lies on the card; a complex ball matrix of order 2·10⁶ takes 1.6·10¹⁴ bytes (*memory*).
- :230 is only the target of `accumulate` with a real factor (:234). There |l| ≤ 2u₀|h| is known on and below the diagonal only, and the kernel also writes above it, inside the blocks of 3072 columns. This does no harm: the contract of `accumulate_kernel` (`Audit/arith/kernels/balls.md`) holds for each place by itself, and nobody reads the upper triangle (:237-248 and the readers of the result take the lower one).
- The pairs of :541-543 go to `cells/block_leaves.py`: a test for zeros (:419 there), a selection (:426), a product that always has two passes (:431), and then the sum at :322 here.
- :321 is only a term of the sum :322.
- None of them enters `ball_mul`. The pieces that `block` and `blocks` multiply by the ball of ω (:452, :478, :508, :510) are cut from F, C and C₂ with their radii, in the coupled kind before :394 makes the pair. They enclose in the full sense.

*Index lists of `accumulate`* (:193, :234, :369, :372-374). They must be in range and without repetition by construction, because `guard_indices` reports only after the kernel has written. At :193 and :234 they are pieces of 0, 1, …, N−1. For the others see the first assumption of `FrequencyForm.__init__`.

*Memory of `accumulate`* (:193, :234, :369, :372-374). In each call the target has its three arrays, these do not overlap, and X shares no memory with them. `accumulate_kernel` needs this (`Audit/arith/kernels/balls.md`, items 5 and 7), and no line tests it. By reading:
- *Targets.* F (:193, :369) is three new arrays of zeros (`cells/cell_form.py:1328, 1484`). C1 and C2 (:372-374) are new zeros (:348-349). W (:234) consists of the two arrays returned by `form_below_ball`, which are the word arrays of F, and of the array of radii of F, set to 0 at :229.
- *X.* At :193, :234, :369, :372 and :374 it is a new product of `hm`. At :373 it is a part of the stored matrix V_i, which was made before C1 and is only read.

## `_real_diagonal` (lines 25-28)

Sets the imaginary parts of the diagonals of the given complex arrays to 0, in place. The callers pass the high and the low words of a ball matrix that encloses a Hermitian matrix X. The diagonal of X is real, so the distance to each centre does not grow, and the enclosure stays true with the old radii. Assumption: X is Hermitian. *Caller:* :168 (H_j, see `eliminate_y`), :238 (a Hermitian form minus and plus Hermitian squares), :307 (`hermitian_ball`), :315 (`batch_from_ball`). The arrays are overwritten: at :168 and :307 they are fresh copies, at :238 and :315 they are not used in another way afterwards. `arith/front.py` has a different function of the same name.

## `_hermitian_lower` (lines 44-46)

For a matrix t (or a batch) it returns the lower triangle of t plus the adjoint of its strictly lower triangle. At each place one summand is 0, so nothing is rounded. The result is a new array; t is not changed and its upper triangle is not used. Off the diagonal the result is exactly Hermitian; the diagonal keeps its imaginary part. A real matrix of radii becomes symmetric. If the lower triangle of a ball matrix encloses that of a Hermitian X, then the function, applied to h, l and r, gives a ball matrix that encloses X. Assumption: X is Hermitian. *Caller:* :165 (H_j), :210 (twice, a pair, by its definition), :305 (not for balls), :306 (`hermitian_ball`).

## `_entry_bound` (lines 49-51)

**Assumes.**
- The ball matrix E (or a batch) is complex and encloses V. *Caller: `_line_sums_bound` (:56) and `inverse_factor` (:296), both with results of (B). A real matrix would stop with a library error, since it has no imaginary part.*
- Rounding to nearest with gradual underflow. *Specification: IEEE 754 on the card.*

**Concludes.** One output, the real array b. Nothing is changed. Each b_ij is ≥ 0, +∞ or not a number. If b_ij is finite, then h_ij and r_ij are finite and |V_ij| ≤ b_ij.

**Computes.** An upper bound of |V_ij|. With p = 1+2⁻⁵⁰ = 1+8u₀: s = RN(|Re h|+|Im h|), t = RN(s·p), c = RN(t+r), b = RN(c·p). The low word is not read.

**Why.** Put m = |Re h|+|Im h|. Then |V| ≤ (1+2u₀)m + r. If s ≥ 2⁻¹⁰²², then b ≥ (1−u₀)⁴p²·m + (1−u₀)²p·r, and both factors suffice: (1−4u₀)(1+16u₀) ≥ 1+2u₀ and (1−2u₀)(1+8u₀) ≥ 1. If s < 2⁻¹⁰²², then s = m exactly, l = 0 (it is a multiple of 2⁻¹⁰⁷⁴ of size below 2⁻¹⁰⁷⁴), and t ≥ s. So |V| ≤ t+r, and b ≥ t+r: for c ≥ 2⁻¹⁰²² because (1−u₀)²p ≥ 1, for smaller c because c is exact and b ≥ c. A finite b has finite summands.

**Used by.** :56 and :296. They use b ≥ |V|, and that a number that is not finite stays visible.

**Open.** Nothing.

## `_line_sums_bound` (lines 54-57)

**Assumes.**
- The complex ball matrix E of order n ≥ 1 encloses V. *Caller: `eliminate_y` (:177, :215), `FrequencyForm.block` (:473); results of (B).*
- n ≤ 2²⁰. *Memory: one complex ball matrix of order 2²⁰ takes 40·2⁴⁰ bytes, about 4.4·10¹³. Only `block` tests n (n < 2¹³, :476).*
- The library adds the entries of a line in some order, each addition rounded to nearest. *Specification: `Assumptions.md`, section 5, `sum`.*
- The library's maximum is one of its arguments, not below any other, and not a number if one of them is not a number. *Specification: `Audit/Common/Assumptions.md`, section 5 (`maximum`) and section 8, L6 (`max` over an array: source of PyTorch 2.9.1).*

**Concludes.** One output, the number r on the card. It is ≥ 0, +∞ or not a number. If r is finite, then all h_ij and r_ij are finite, and for each row and each column:
1. Σ|V_ij| ≤ (1+2⁻³²)·r, and Σ|V_ij| ≤ r if r < 2⁻¹⁰²². Hence Σ|V_ij| ≤ RN(r·(1+2⁻³⁰)). This is what :177 and :215 use.
2. If n < 2¹³ and r ≥ 2⁻¹⁰²², then Σ|V_ij| ≤ RN(r·(1+2⁻⁴⁰)). This is what :475 uses.

**Computes.** The larger of the largest row sum and the largest column sum of |V|: first b of `_entry_bound`, then r = the maximum of all computed column sums and row sums of b.

**Why.** A computed sum of n numbers ≥ 0 is at least (1−u₀)ⁿ⁻¹ times the exact sum, in any order. For n ≤ 2²⁰ this factor is ≥ 1−2⁻³³, and (1−2⁻³³)(1+2⁻³²) ≥ 1. Below 2⁻¹⁰²² sums are exact. For n ≤ 2¹³−1 we need (1+2⁻⁴⁰)(1−u₀)ⁿ ≥ 1. The left side is at least 1+2⁻⁴⁰−8191·2⁻⁵³−8191·2⁻⁹³ = 1+2⁻⁵³−8191·2⁻⁹³ > 1.

**Used by.** :177, :215, :473.

**Open.** Nothing.

## `park_snapshot` (lines 60-79)

*The list calls this glue. But `cells/cell_form.py:1503-1514` rebuilds a form from its result, so it gets a short contract.*

**Assumes.**
- The six inputs are those that `_finish_form` returns for part "A": F, the strips G_j, a list Hyy, the touch lists, shares, and the sorted column lists. *Caller: `cells/cell_form.py:1481`, the only call, directly after `assemble` (:1479-1480 there).*
- Only the lower triangle of F is needed later. *Caller: all readers of F in this file use lower blocks only; see `eliminate_y` and `FrequencyForm.__init__`.*
- G_j is exactly 0 outside its column list, and every entry of Hyy is empty in part "A". *Caller: `CellForm.assemble`; see `_finish_form`.* Neither fact is tested, and the function drops these data without a word.
- 0 ≤ n0 ≤ N. *Caller: n0 is the number of ξ and x unknowns, and part "A" has no added columns.*
- A copy to pinned host memory is complete when the call returns. *Specification: PyTorch, a copy without the option "non-blocking"; `Assumptions.md`, section 8, N17 (a), with a document.*

**Concludes.** It returns copies of strips of F, copies of the listed columns of each G_j with the column list, a flag "large", the touch lists and the shares. The inputs are not changed. The strips are rows a to b, columns 0 to b. They are cut at the multiples of 2048 below n0, at n0 + multiples of 2048, and at N. So together they contain the lower triangle of F. High words, low words and radii are copied without change. If there are more than `host_limit` bytes (40 for each entry), the copies lie in host memory, otherwise on the card. For arithmetic that is not ball arithmetic full rows are copied; no certified call takes this.

**Computes.** Copies only; no arithmetic on matrix entries.

**Why.** Copies are exact. The cut points contain 0 and N. By reading not much hangs on N17 (a): the strips are read only by later copies back to the card on the same stream (`cells/cell_form.py:1505-1514`), and one stream works in order.

**Used by.** `cells/cell_form.py:1481`; read back at `cells/cell_form.py:1491-1514`.

**Open.** Nothing.

## `zero_strips` (lines 94-122)

*The list calls this glue. The enclosures of all G_j start from it, so it gets a short contract.*

**Assumes.**
- Strips of an **earlier** call are not used any more. The function may give out the same memory again and clear it (`HOST_ARENA`, :82, a global value). *Caller: `cells/cell_form.py:1344`, reached from :1329 and :1485 there. At :1485 the strips of part "A" were copied by `park_snapshot` and dropped before (:1478-1483). Forms are made one after the other in one process, and `eliminate_y` (:167) and `FrequencyForm.__init__` (:358) keep only products of the strips.*
- Pinned host memory can be read and written by the card at the same address. *Specification: CUDA, page-locked memory with unified addressing; `Assumptions.md`, section 8, N17 (b). The test :105 does not show it: it compares the address with itself, so it shows only that no copy was made.* PyTorch's notes on CUDA (2.9) say that its pinned memory comes from `cudaHostAlloc`; for such memory the CUDA Runtime API says that the card uses the same address (`Assumptions.md`, section 8, N17 (b); [links](../Common/Sources.md#n17)). The memory is recorded (:104) before this test. If the test fails and the failure is caught (`cells/block_leaves.py:304, 339`), a later call uses the memory without a new test. By reading this is harmless: the strips lie only in the array that the library made for the card, whatever its address.
- Work on the card that still uses the old strips has ended. *Test by waiting: :106.*

**Concludes.** For each entry r of `rows` one ball matrix with r rows and n columns, all words and radii exactly 0; for an empty entry nothing. So each encloses the zero matrix with radius 0. The strips do not overlap. The global `HOST_ARENA` may be replaced and its memory is overwritten.

**Computes.** If 40·(entries of all strips + n²) is below `host_limit`, new zero arrays on the card. Otherwise one block of host memory, 40 bytes for an entry: 16 for the high word, 16 for the low word, 8 for the radius. :121 tests the alignment.

**Why.** Bytes 0 are the number +0. Strip after strip starts where the last one ended, and 44 bytes for each entry were reserved for 40 used.

**Used by.** `cells/cell_form.py:1344`. `cells/block_leaves.py:849` gives the memory back when all leaves are written.

**Open.** Nothing.

## `eliminate_y` (lines 125-252)

The form is q(y, z, u) = w\*F°w + Σ_j (y_j\*H_jy_j + 2 Re y_j\*G_jw), with w = (z, u). z has n_x numbers, the last `n_cols` of them are the added columns κ.

**Assumes.**
- `ar` is ball arithmetic. *Caller: `BallBackend` at `cells/block_leaves.py:276` and `cells/block_zero.py:395`.* The branch :137-153 for other arithmetic has no error bound and **claims nothing**.
- F° is Hermitian and the lower triangle of F encloses that of F°. H_j is Hermitian and the lower triangle of Hyy[j] encloses that of H_j. G_j is enclosed by Fy[j]. *Caller: `_finish_form` (:606), from `CellForm.assemble`. No line tests "Hermitian".*
- G_j is exactly 0 outside the columns named in its touch list and the added columns. *Caller: the same. No line tests it. A missing name would drop a term, and the result would be too large.*
- The column lists are inside 0…N−1. *Caller: `_offsets` (`cells/cell_form.py:1361-1375`): the lists of the own modes, κ and the rows are disjoint intervals of 0…N−1, and only own modes are named.* **No test sees these lists here:** they are used only to pick and to place columns (:179, :181), not in `accumulate`. An index that occurs twice would do no harm, since the same column would be written twice. The lists for `accumulate` (:193, :234) are pieces of 0, 1, …, N−1, so they are inside and have no index twice.
- Contracts of `form_below_ball`, `abs_sums`, `add_to_diagonal`, `pow2_exponent` (`arith/front.py:455, 34, 49, 100`), `_line_sums_bound`, and (B).
- The library's `max` over an array and `clamp` hand on "not a number". *Specification: `Assumptions.md`, section 8, L6; source of PyTorch 2.9.1.*
- Nothing is assumed of the Cholesky factors, triangular solves and scales. They are proposals.
- The tables of moduli of `ar` fit (Lean: `BackendFits`). *Supplier: `BallBackend` with its 100 bits (`cells/block_leaves.py:276`, `cells/block_zero.py:395`), `ModuliPlan.__init__` and `device_struct`; see `arith/residue_product.md`, `ModuliPlan.device_struct`, Open.*
- N + 256 < 2³², N − n_x ≤ 2²⁰, and each H_j has order at most 2²⁰. *Memory: a complex ball matrix takes 40 bytes for an entry, so order 2²⁰ takes about 4.4·10¹³ bytes and order 2³¹ about 1.8·10²⁰.*
- `accumulate` (:193, :234) does not hide a word that is not finite: at a place that it writes, a finite new high word shows that both old words there were finite. *Contract of `pair_sum`, conclusion 1 (`Audit/arith/kernels/balls.md`), with which the kernel adds; proved in Lean there. `BallBackend.accumulate.contract_place` (`Audit/arith/backends.lean`) concludes it, for a complex target and a real factor, so the Lean theorem does not assume it.* It is used for the diagonal of P at the places of z: a finite diagonal of the result shows that those words of P were finite.

**Concludes.** For N = n_x (no multipliers) and for N > n_x: the function returns a pair (hi, lo) of order n_x. Its diagonal is real, and all words below the diagonal are finite. (Test in `form_below_ball`, `arith/front.py:476-478`, with `n_add` = 1, or test :247; both sums contain all words.) A diagonal word can still overflow in the last subtraction, which no line here tests. Then nothing is claimed, and `eliminate_front`, the next step of both callers, refuses the pair (`arith/front.py:386, 406`). If the diagonal is finite, then for the matrix A that the pair stands for:
- every H_j is positive definite;
- z\*Az ≤ sup_u inf_y q(y, z, u) for every z. Without multipliers the supremum is absent.

The other outputs: the holder of F is emptied (:129), the lists Hyy and Fy are filled with "None" (:167), the memory of F is overwritten and is the memory of the result; `info` gets `min_pivot`, `diagonal_allowance`, `eps`. No line of the program reads these three numbers. The fault word is 0 at the return (:203, :249).

If a test fails, there is no result, and the arrays of the form are half changed. Nothing uses them: the form is local to `assemble`. `cells/block_leaves.py:304, 339` catch the failure, and stores are emptied if a fault was reported (282-292 there). If the factorisation at :213 fails, the library raises an error of its own, which `cells/block_leaves.py:36` does not name. Then the job ends without a result.

**Computes.**
1. For each j: a proposal L_j for the inverse Cholesky factor of H_j, taken as an exact matrix. E_j ⊇ L_jH_jL_j\* − I. e = the maximum over a group of RN(r·(1+2⁻³⁰)), r from `_line_sums_bound`. *Test* :187: 0 ≤ e < 2⁻²⁰; "not a number" fails.
2. F ← F − f·Σ_j (L_jG_j)\*(L_jG_j) with the exact fraction f = 1/(1−e), in blocks of 3072 columns on and below the diagonal.
3. A pair P below the ball matrix F (`form_below_ball`). Without multipliers P is the result.
4. Otherwise D = −P_uu, exact and Hermitian. A proposal L for its inverse factor, E ⊇ LDL\* − I, e' as before but not a maximum over a group. *Test* :216: e' < 10⁻⁶; e' cannot be negative.
5. W = P_zz + (1−e')·(L·P_uz)\*(L·P_uz) in balls. The pair P counts as exact here, so the radii start again from 0.
6. Powers of two w_i near the square root of the diagonal, for κ near the larger of this root and 2⁻⁸; w_i = 1 if the root is at most 2⁻¹⁵⁰. With s = Σ_j r_ij/w_j and s′ = Σ_j |words of entry ij|/w_j, both from `abs_sums` with RU: λ_i = the larger of 2⁻⁶⁰⁰ and RN of w_i·(s + 2⁻¹⁰²s′)·(1+2⁻³⁰)². *Test* :247: all λ_i are finite. As the sums run over all words and radii of the lower triangle, these are finite, too.
7. The diagonal is lowered by λ, rounded down.

**Why.**
- *y.* (1−e)I ≤ L_jH_jL_j\* gives H_j > 0 and H_j⁻¹ ≤ f·L_j\*L_j. So inf_y q = w\*F°w − Σ(G_jw)\*H_j⁻¹(G_jw) ≥ w\*(F°−fΣ(L_jG_j)\*L_jG_j)w ≥ w\*Pw.
- *u.* D ≤ (1+e')(L\*L)⁻¹, so D⁻¹ ≥ (1−e')L\*L, and sup_u w\*Pw = z\*(P_zz + P_uz\*D⁻¹P_uz)z ≥ z\*Wz.
- *Radii.* |x_i||x_j| ≤ ½(w_i/w_j·|x_i|² + w_j/w_i·|x_j|²), so an error matrix with |Δ_ij| ≤ r_ij is at most the diagonal matrix of w_iΣ_jr_ij/w_j.

- *Rounding of λ.* s is rounded upwards. Adding a number ≥ 0 and multiplying by 1+2⁻³⁰, each rounded to nearest, never goes below the first number. The product with the power of two w_i is exact, or it is below 2⁻¹⁰²² and 2⁻⁶⁰⁰ replaces it. So λ_i ≥ w_iΣ_jr_ij/w_j. The part 2⁻¹⁰²s′ is not needed for the inequality; it makes a word that is not finite visible. `add_to_diagonal` rounds down.

**Used by.** `_finish_form` (:606). From there `cells/block_leaves.py:363-376` (one coupled block with added columns) and `cells/block_zero.py:402-419`. They use that the pair is below the form; `eliminate_front` reads the lower triangle only.

**Lean.** `eliminate_y.contract` (`elimination.lean`), about the definition `eliminate_y` (ball arithmetic only). It gives the conclusions above: every H_j is positive definite, the words below the diagonal of the result are finite and its diagonal is real; if the diagonal is finite, the lower triangle is finite and z\*Az ≤ sup_u inf_y q. It uses `mm`, `hm`, `accumulate` and `evaluate` of `arith/backends.lean` and `form_below_ball` of `arith/front.lean`, with no stand-in. It assumes: the facts on the number system and the card library of the supporting proofs; `clamp` hands on "not a number" (`hL6`); both halves of `frexp` (`hFrexp`, `hL11`); the three sizes of Assumes; the tables of moduli fit (`BackendFits`). The short way of the products is modelled with the switch value "two_pass". The number of modes in a group (:157) is any positive number there. The definition writes lines 237-248 (steps 6 and 7) as a call of `form_below_ball` with `n_add` = 2. The balls W of step 5 are enclosed off the diagonal only in the weaker sense, so the proof of `form_below_ball` is repeated in this file. The numbers for reports (:186, 201, 251) are not modelled. A run is shown only for order 0 and no mode (`exists_result`, `exists_example`). There the program itself would stop, since line 156 divides by N. No run is shown for other sizes.

**Open.** Nothing.

## `inverse_factor` (lines 255-299)

**Assumes.**
- The ball matrix H, or batch, encloses in **all** entries a Hermitian matrix X, or one for each member. *Caller: :360 and :521 pass a result of `hermitian_ball`. :509 passes D(ω), built from full Hermitian pieces, see `FrequencyForm.blocks`.*
- The order is ≥ 1 and at most 2²⁰. *Memory, as for `_line_sums_bound`.*
- `ar` is ball arithmetic. *Caller: as for `eliminate_y`.* Otherwise the return at :266 gives the number 0 as error and **claims nothing**; the call :549 is of this kind and no certified call reaches it.
- Library `sum` and `amax`. *Specification: `Assumptions.md`, section 5, and section 8, L6; source of PyTorch 2.9.1.*
- The tables of moduli of `ar` fit (Lean: `BackendFits`). *Supplier: as for `eliminate_y`.*

**Concludes.** It returns L (ball matrix with low words as computed and radius 0, so one exact matrix for each member) and eps, a number for each member on the card. H is not changed.
1. For each member: if eps < 1 (this is false for "not a number"), then L is finite, each row sum and column sum of |LXL\*−I| is ≤ eps, X is positive definite, and L\*L/(1+eps) ≤ X⁻¹ ≤ L\*L/(1−eps).
2. Without `refine`: eps < 10⁻⁶ for all members. *Test* :298.
3. With `refine`: **nothing is said about the size of eps.** The caller must test it. The only such call is :521, tested at :528.

**Computes.** g = the high words of H, d = its diagonal. *Test* :260: d > 0. L = a proposal for the inverse Cholesky factor. Without `refine` a failed factorisation stops the call (:263). With `refine` a failed member starts from L = I, and 1 to 5 steps L ← L − ½EL follow for all members together, with E ⊇ LXL\*−I. The first step is always made; after each step the loop goes on only if some member has a largest entry of E between 10⁻²¹ and 0.1. Each new L is formed as a ball, and then its radius is set to 0. This only chooses another exact L. At last eps = RN(r·(1+2⁻³⁰)), where r = the largest computed row or column sum of `_entry_bound`(E), for the E of the last L.

**Why.** The bound of the sums is that of `_line_sums_bound`. V = LXL\*−I is Hermitian, so all its eigenvalues are at most its largest row sum: |V| ≤ eps. With eps < 1: L is invertible, X = L⁻¹(I+V)L⁻\* > 0, X⁻¹ = L\*(I+V)⁻¹L, and (I+V)⁻¹ lies between 1/(1+eps) and 1/(1−eps). Which L is taken, and how many steps, does not matter.

**Lean.** `inverse_factor.contract` (`elimination.lean`) proves conclusions 1 to 3, with `BallBackend.mm` and `evaluate` of `arith/backends.lean`. It assumes that H encloses Hermitian matrices, that the order is at most 2²⁰, and `BackendFits`. For stacked H it also assumes `Multiplies` of the batched product; `batch_mul_multiplies` (`cells/FrequencyFormProofs.lean`) supplies it from the theorem of the call. `inverse_factor.exists_result` shows a run with the mark off only with `refine`, for one matrix only if `mm` takes its short way; `exists_example` is one matrix of order 1. Nothing there bounds eps.

**Used by.** :360, :509, :521; :549 not for balls.

**Open.** Nothing.

## `hermitian_ball` (lines 302-308)

For a ball matrix X, or a batch, whose lower triangle encloses that of an exact Hermitian matrix, it returns a new ball matrix: `_hermitian_lower` of the three arrays, then `_real_diagonal` of the two words. The result encloses the same matrix in all entries, its high and low words are exactly Hermitian, and its radii are symmetric. X is not changed, since each of the three arrays is new before the diagonal is written. Assumption: the exact matrix is Hermitian. *Caller:* :360 (H_i), :388 and :421 (F_uu, F_zz), :522 (the ξ block of the S of `blocks`), `cells/block_leaves.py:426, 431` (the S of `blocks`, whose upper triangle may be meaningless; it is not read). The callers use that the upper triangle becomes valid. For other arithmetic (:305) the same without radii.

## `batch_from_ball` (lines 311-327)

**Assumes.**
- For each member the lower triangle of X encloses that of a Hermitian matrix Y. *Caller: `cells/block_leaves.py:432`. X is a selection of rows and columns of a `hermitian_ball` (:426 there) or a product T\*ST with S from `hermitian_ball` (:431 there).*
- The arrays of X are not needed afterwards. *Caller: the same; X is a new array and is not used again.*
- The order n is below 2²². *Memory: one ball matrix of order 2²² takes 40·2⁴⁴ bytes, about 7·10¹⁴.*
- Contracts of `column_weights` (`cells/field_products.py:91`), `pow2_exponent`, and (B) for one subtraction. From `pow2_exponent` both halves of 2^(e−1) ≤ v < 2^e are used, for the loss by underflow; *specification: `Assumptions.md`, section 8, L11; CUDA math API and C11 for `frexp`, source of PyTorch 2.9.1.*
- `sum` rounds each addition to nearest, `clamp` hands on "not a number". *Specification: `Assumptions.md`, section 5, and section 8, L6; source of PyTorch 2.9.1.*

**Concludes.** It returns (hi, lo) and a number for reports; the caller drops this number. hi and lo are the arrays of X, with a new diagonal. The upper triangle has no meaning. For each member: **if** the stored lower triangle is finite, the pair stands for a Hermitian matrix that is ≤ Y.

**It does not test that the pair is finite**, and ρ_i is not tested. *Example* with n = 1: h = 2¹⁰²¹, r = 7·2¹⁰²⁰. Then λ is about 7·2¹⁰²¹ and finite, |h|+λ overflows, ρ = +∞, the new diagonal is not a number, its radius is +∞, and the test ∞ ≤ ∞ passes. An infinite h_ii passes in the same way, and no line here looks at a word off the diagonal that is not finite. Such a pair is recorded as a good leaf, but it claims nothing. *Later test, when the leaf is added to its front:* `elimination/kernels/factor.cu:358-360, 369` sets a bit for each word of the lower triangle that is not finite (|h| < 10²⁰⁰ fails for ∞ and for "not a number", and so does the comparison of l with h); for a leaf that is packed first, `elimination/kernels/factor.cu:130`. The bit is read before the front is used, and every leaf is read once: `Audit/elimination/numeric.md` (the assumption on `load`), `Audit/elimination/block.md` (`eliminate_block`, first assumptions and conclusion 3). `Audit/count/tree_stage.md`, `run`, conclusion 6, says it for the whole block: every stored leaf was finite, of coupled and of uncoupled cells.

**Computes.**
- w_i = powers of two between 2⁻¹⁴⁹ and 2⁵¹², near the square root of |h_ii|, and at least 2⁻⁷ for the last `n_cols` places; w_i = 1 if the root is at most 2⁻¹⁵⁰.
- λ_i = the larger of 2⁻⁶⁰⁰ and RN of w_i²·(1+2⁻²⁹)·(row sum i + column sum i of r_ij/(w_iw_j), lower triangle). The diagonal counts twice, which only lowers more.
- ρ_i = RN((|h_ii|+λ_i)·2⁻¹⁰²).
- The new diagonal is the centre of the ball for (h_ii+l_ii) − RN((λ_i+ρ_i)(1+2⁻⁵⁰)). *Test* :323: its radius is ≤ ρ_i, and λ_i is finite.

**Why.** As in `eliminate_y`, Y ≥ the matrix of the words minus the diagonal of w_iΣ_jr_ij/w_j. The factor 1+2⁻²⁹ pays for the roundings of the sums. The computed diagonal exceeds the exact difference by at most ρ_i, and ρ_i was subtracted, too. Quotients r_ij/w_i that underflow lose at most 2⁻⁸⁵⁰w_i² in all. For w_i ≤ 2⁹⁰ the spare factor (1+2⁻⁵⁰) on 2⁻⁶⁰⁰ pays for it. For larger w_i we have w_i² ≤ 5|h_ii|, and the spare factor on ρ_i pays.

**Used by.** `cells/block_leaves.py:432`. The pairs go to the host and are written as leaves.

**Lean.** `batch_from_ball.contract`: if the stored lower triangle of a member is finite, the pair stands for a matrix ≤ Y. X need only enclose in the weak sense, below the diagonal as it is and on the diagonal with imaginary words set to 0, so the pairs of the second way of `blocks` are covered. It assumes: n < 2²²; `clamp` hands on "not a number" (`hL6`); both halves of `frexp` (`hFrexp`, `hL11`). `column_weights` and the subtraction are the functions of the supporting models. It rests on a copy of an earlier helper file for RND-142, second version, with a counting lemma that does not load the earlier Lean library `Breakdown` (`Support/NSOrbit/Proofs/LapRnd142V2NoBreakdown.lean`). It uses no placeholder. That a run exists is shown only for order 0.

**Open.** Nothing.

## `FrequencyForm.__init__` (lines 338-422)

Here the frequency ω_i of each own mode i stays free. For mode i let V_i be the matrix `Y1` with rows u_i; its columns belong to y_i (part V_i') and to the unknowns x_i of `ix_x` (part V_i''). With w = (z, u) the form is

q_ω = w\*F°w + Σ_i [ y_i\*H_iy_i + 2 Re y_i\*G_iw + 2ω_i Re u_i\*(V_i'y_i + V_i''x_i) ].

**Assumes.**
- The assumptions of `eliminate_y` on `ar`, F°, H_i, G_i, on the touch lists and the index lists. *Caller: `_finish_form` (:601); no other call.* Here the lists do go into `accumulate` (:369, :372-374), sorted or shifted, so an error would only be reported after the kernel has written (`guard_indices`, `arith/balls.py:1131-1146`). They are right by construction: the touch list is a set of different names of own modes, their intervals are disjoint (`cells/cell_form.py:1361-1375`), and `ix_rows[i]` − n_x lies in 0…N−n_x−1.
- F°, G_i are those for ω = 0, and V_i encloses the factor of ω_i. *Caller: test :597-600 (ω = 0, rows present, reference frequency given), and `cells/cell_form.py:448`. Page `cells/cell_form.md`: `_own_terms` concludes that `own_row_freq[i]` encloses i yV P, and `cell_form`, conclusion 2, composes it with this form. ω of a mode enters its rows at `cells/cell_form.py:447` and `:450` only.*
- The lists `ix_x[i]` and `ix_rows[i]` increase, and `ix_rows` are all ≥ n_x. *Caller: `cells/cell_form.py:1366-1375`.*
- For the kind "uncoupled": F° has no entry between unknowns or rows of two different own modes. *Contract of `assemble`, conclusion 5, page `cells/cell_form.md`; the kind is chosen at `cells/block_leaves.py:330` only for a cell whose harmonics are all (0, d). Test :402 for the G_i only. For F° no line tests it, and :407-422 would drop such an entry without a word.*
- `hold_owner` is a position in the list of own modes. *Caller: `cells/block_leaves.py:326, 332`; default 0 (:604).*
- The list `ii` of columns (:358) increases without repetition; the loop that fills only the lower triangle needs this. *It joins the columns of the touched modes and lists and the added columns, which are disjoint (above).*
- The tables of moduli of the arithmetic object `ar` fit (`BackendFits`, `arith/balls.md`). *By reading.*
- Contracts of `inverse_factor`, `hermitian_ball`, `form_below_ball`, and (B).

**Concludes.** Every H_i is positive definite. Let L_i, eps_i be the results of `inverse_factor` and f_i = 1/(1−eps_i), exact. Define the Hermitian matrix M(ω) by

w\*M(ω)w = w\*F°w + 2Σω_i Re u_i\*V_i''x_i − Σ f_i|L_i(G_iw + ω_iV_i'\*u_i)|².

1. For all real ω at once: inf_y q_ω ≥ w\*M(ω)w.
2. M(ω) has the blocks M_zz = A, M_uz = B(ω) = F_uz + ωC_z, −M_uu = D(ω) = ωC₂ω − F_uu − ωC_u − C_u\*ω. Here ω is the diagonal matrix with ω_i on the rows of mode i, and F_uz, F_uu, C_z, C_u, C₂ do not depend on ω. C₂ is ≥ 0 and has no entry between two modes.
3. *Kind "coupled":* `pieces` = a pair of order n_x (:394 cuts F to its first n_x rows and columns) that stands for a matrix ≤ A, if its words are finite; ball matrices enclosing F_uzᵀ, F_uu, C_zᵀ, C_u, C_u\*, C₂ in all entries (ᵀ: transposed without conjugation). `form_below_ball` is called with `n_add` = 0 (:394), so it tests only the radii. The diagonal of the pair has imaginary words 0. A word of the pair that is not finite is refused later, by `eliminate_front` (`arith/front.py:386, 406`; its first conclusion on the page `arith/front.md`). For such a word of E stays not finite at the same place in the result of `gram_lower_bound` (its section there), and after :488, which changes only the diagonal, an entry with such a word still has one (`add_to_diagonal`). The test `arith/front.py:450` mostly stops earlier, but it hangs on what `clamp` does with "not a number" (L6), so it is not the supplier.
4. *Kind "uncoupled":* `pieces` is a table. Its key is (number of x_i, number of rows, number of ξ_i). Its value is the list of own positions with these sizes and seven batches of ball matrices: A, F_uz, F_uu, C_z, C_u, C_u\*, C₂, each restricted to (x_i, κ) and u_i and valid in all entries. (Here x_i stands for all unknowns of `ix_x[i]`, the ξ first.) The κκ block of A stands only in the member `hold_owner` and is exactly 0 in the others. Let M_n(ω) be the member form of mode n, made from these seven pieces like M(ω) in 2. Then for all real ω, w\*M(ω)w is exactly the sum of the M_n(ω) over n. A single M_n need not lie below q_ω with the other modes set to 0, because the κκ block can be missing in it.
5. Other fields: `n_tests` (rows of each mode), `n_cols`, `n_x`, `n_xi`, `kind`, `ar`; `eps_y` and `n_fronts` are reports that nobody reads.

The holder of F and the lists Hyy, Fy, Y1 are emptied (:340, :358), and the memory of F is overwritten. The other branches :395-396 and those with `is_ball` = 0 claim nothing (not taken). After a failure nothing is left but the caller's stores; see `eliminate_y`.

**Computes.** For each own mode: L_i, eps_i from the enclosed H_i. Z₀ = L_iG_i in the touched and the added columns, Z₁ = L_iV_i'\*. Then in balls F ← F − f_iZ₀\*Z₀ (on and below the diagonal), C ← C − f_iZ₁\*Z₀ and + V_i'' in the columns x_i, C₂ ← C₂ + f_iZ₁\*Z₁. At the end the pieces are cut out; the lower blocks of F are enough, because u stands after z and the lists increase.

**Why.** inf over y_i of y_i\*H_iy_i + 2 Re y_i\*g is −g\*H_i⁻¹g ≥ −f_i|L_ig|², with g = G_iw + ω_iV_i'\*u_i. This holds for each ω, and L_i, f_i do not depend on ω. Multiplying out the square gives 2.

**In Lean.** `FrequencyForm.__init__.contract` (`cells/FrequencyFormInit.lean`) concludes 1 to 3 for a run without a report, and `FrequencyForm.__init__.member_contract` (`cells/FrequencyFormProofs.lean`) the enclosures of conclusion 4. The identity that w\*M(ω)w is the sum of the member forms is `sum_of_member_forms` and `form_eq_blocks` (`cells/FrequencyFormSum.lean`). Not in Lean: conclusion 5; L_i and f_i ≥ 1 are only shown to exist and are not tied to the results of `inverse_factor`; the reports; the order of the own modes. Assumptions that no theorem supplies: the enclosures of F°, H_i, G_i and V_i, that G_i is 0 outside the columns `ii`, and the order of x, ξ and rows among the modes (from `assemble`, its page only, and by reading); F° without entries between two modes for "uncoupled" (`assemble`, conclusion 5, page only); `BackendFits` for the program's tables (by reading); sizes below 2²⁰ and n + ν + 256 < 2³²; `frexp` and `clamp` as in L11 and L6; the facts about the library called `OutsideFactsV5`. No run of the loop without a report is shown.

**Used by.** `_finish_form` (:601); the fields in `block`, `blocks`, and `n_xi`, `n_cols` at `cells/block_leaves.py:367, 398`.

**Open.** Nothing.

## `FrequencyForm.count_xi` (lines 424-426)

Counts the indices of a list that are below `n_xi`. The caller (:404) passes `ix_x[i]`. This list increases and holds first the ξ unknowns of the mode, all below `n_xi`, then its x unknowns, all at least `n_xi` (*caller:* `cells/cell_form.py:1366-1374`; `n_xi` is the end of the ξ part, :603). So the number is kx, and the **first** kx places are exactly the ξ unknowns. `blocks` uses this when it eliminates the first kx unknowns.

## `FrequencyForm.frequencies` (lines 428-433)

**Assumes.**
- The entries of `omegas` are exact fractions. *Caller: `block` (:439) and `blocks` (:506), with the lists of `cells/block_leaves.py:317`; the numbers are made at `cells/leaf_data.py:380`.*
- Contract of `rational_to_ball` (`arith/balls.py:203`): the ball encloses the fraction, with rounding upwards of the radius.
- For `block`: one repeat number for each frequency. *Caller: `cells/block_leaves.py:317` gives one ω for each own mode, and `n_tests` (:350) has one number for each own mode.* The library stops if the lengths differ, except that a single repeat number is used for all frequencies.

**Concludes.** One output, a real ball vector: the ball of ω_0 repeated `repeat[0]` times, and so on. Each entry encloses its ω exactly in this sense; nothing is rounded besides `rational_to_ball`. For other arithmetic only the high words, no claim (not taken).

**Computes.** The balls (h, l, r) of the fractions, copied to the card.

**Why.** Copies of doubles are exact.

**Used by.** :439 with the numbers of rows of the own modes, so entry k belongs to the mode of row k; :506 with repeat 1.

**Open.** Nothing.

## `FrequencyForm.block` (lines 435-489)

**Assumes.**
- `pieces` as concluded by `__init__` for the kind "coupled". *Caller: `cells/block_leaves.py:367`, only in the branch for coupled cells; the kind is set at :330 there.*
- `omegas` has one real ω_i for each own mode, in the order of the own modes. *Caller: `cells/block_leaves.py:317` picks the modes with second number l from the list of :245 there. That list has them first, for n = −J, …, J, and the own modes are the same ones in the same order (`cells/leaf_data.py:93, 101-105, 216`, `cells/cell_form.py:1314-1316`). No line tests the order.*
- Contracts of `gram_lower_bound` (`arith/front.py:421`), `row_norms`, `to_integers` (`arith/residue_product.py:348, 368`), `add_to_diagonal`, `_line_sums_bound`, and (B).
- The number of rows is < 2¹³. *Test :476.*
- The number n of columns is < 2²². *Memory; no line tests it.*
- The diagonal of the pair for A has imaginary words 0. *`__init__`, conclusion 3.*
- The tables of moduli of the two arithmetic objects (64 and 80 bits) fit (`BackendFits`). *By reading.*
- `clamp` hands on "not a number". *Specification: `Assumptions.md`, section 8, L6; source of PyTorch 2.9.1.*

**Concludes.** It returns a pair (hi, lo) of order n_x for a matrix P. If the lower triangle is finite and no fault is reported (this includes the report of `to_integers` at :482), then for every z

z\*Pz ≤ z\*Az + sup_u (2 Re u\*B(ω)z − u\*D(ω)u) = sup_u w\*M(ω)w ≤ sup_u inf_y q_ω.

The supremum may be +∞; **D(ω) > 0 is not claimed and not needed.** Fields changed: `eps` and `allowance`, reports. `pieces` is not changed, so the function can be called for one ω after the other. The function reads neither the fault word nor the finiteness of the last correction. *Both are tested by the next step:* `eliminate_front` demands finite row bounds and fault word 0 (`arith/front.py:386, 405-406`; called at `cells/block_leaves.py:374`), and `cells/block_leaves.py:377` reads the word again before the result is recorded. After a failure of one ω without a fault the next ω uses the same `pieces` (:378-383 there); after a fault all blocks of the group fail.

If the number at :473 is not finite, the conversion to a fraction at :475 raises an error that nobody catches: no result. The branch :460-462 has no claim and is not taken.

**Computes.**
1. Powers of two W = diag(w_i), only for scale. D̂ ⊇ W·D(ω)·W.
2. L = a proposal for the inverse Cholesky factor of D̂. The test at :454 is only a filter.
3. N ⊇ LD̂L\* (64 bits). eps = the larger of 0 and RN(r·(1+2⁻⁴⁰)) − 1, exact fraction, r from `_line_sums_bound`. *Test* :476: eps < 10⁻⁶.
4. η = 2⁻³⁶, t = 1−eps−η (exact). K ⊇ t·LWB(ω), stored transposed (80 bits), then its centres are rounded to multiples of a power of two in each row, with 71 bits. The stored array has n_x rows and one column for each row unknown, because the pieces F_uzᵀ and C_zᵀ have this shape (:388-389). It is handed over transposed (:485), so K has n_x columns, as many as A.
5. e_i = an upper bound of the length of the error of column i of K: radii (RU) plus the rest of the last rounding. The range of the radii is not tested (:481, `range_check` off). That is enough: an infinite length gives an infinite loss, which the next step refuses.
6. P' ≤ A + K\*K for the stored K (`gram_lower_bound`), then the diagonal is lowered by RN(e_i²·n_x·2.01/η·(1+2⁻⁴⁰)), at least 2⁻⁶⁰⁰, rounded down.

**Why.** Put v = LWBz and u = WL\*v/(1+eps). From LD̂L\* ≤ (1+eps)I: 2 Re u\*Bz − u\*Du ≥ |v|²/(1+eps) ≥ (1−eps)|v|². The stored K has Kz = tv + d with |d|² ≤ n_xΣe_i²|z_i|² (Cauchy–Schwarz). So |Kz|² ≤ (1+η)t²|v|² + (1+1/η)|d|², (1+η)t² ≤ (1+η)(1−eps−η) ≤ 1−eps, and 1+1/η ≤ 2.01/η. Small e_i, whose square underflows, are paid by 2⁻⁶⁰⁰.

**In Lean.** `FrequencyForm.block.contract` (`cells/FrequencyFormBlock.lean`) concludes the first inequality of "Concludes" for the pair returned. `FrequencyForm.block.after_init` (`cells/FrequencyFormAfter.lean`) joins it with `__init__`. The calls of `evaluate` for W·D·W and for LWB, of `row_norms`, `to_integers` (with `quantise`) and `add_to_diagonal` are those of `cells/FrequencyFormCalls.lean` and `cells/FrequencyFormKernelCalls.lean`, each with its theorem. Further assumptions: `BackendFits` and n < 2²², as above; `frexp`, `clamp` (L11, L6) and `OutsideFactsV5`; for `after_init` also the assumptions of `__init__`. No run without a report is shown.

**Used by.** `cells/block_leaves.py:367`.

**Open.** Nothing.

## `FrequencyForm.blocks` (lines 491-554)

**Assumes.**
- `pieces` as concluded by `__init__` for the kind "uncoupled". *Caller: `cells/block_leaves.py:393`, only for uncoupled cells.*
- `omegas[a][n]` is the frequency of the own mode at position n in the block a. *Caller: `cells/block_leaves.py:317, 393`, as for `block`. No line tests the order.*
- The first kx unknowns of each member are the ξ. *`count_xi`.*
- Contracts of `inverse_factor`, `hermitian_ball`, `frequencies`, `form_below_ball`, `eliminate_front` (`arith/front.py:455` and its page), and (B).

**Concludes.** It returns a table. Its key is (a, n), its value a batch S of ball matrices and a place k in it. `pieces` is not changed; `n_fronts` is a report. Write M for the member form M_n(ω) of this mode (`__init__`, conclusion 4) with ω = `omegas[a][n]`, and w = (ξ, x, κ, u) for its own unknowns. If no fault is reported, then for each key:
1. D(ω) is positive definite, and so is the ξξ block after the elimination of u.
2. The **lower triangle** of S[k] encloses that of a Hermitian matrix T (in the second way S[k] is a pair with radius 0, and it encloses in the weak sense: |low| ≤ 2u·|high|, `Audit/Common/Words.md`, section 2; what follows from this is on the page `cells/block_leaves.md`, `CellLeaves.run`, *The second way*), and for all (x, κ): (x,κ)\*T(x,κ) ≤ inf_ξ sup_u w\*Mw. For the whole form only the sum counts: for all x and κ, the sum of the left sides over all modes of the block a is ≤ inf_ξ sup_u inf_y q_ω. After the second way below the upper triangle has no meaning. The caller uses the lower triangle only (`cells/block_leaves.py:418, 426, 431`).
3. In the first way T is made by exact formulas from the exact matrices A, B, D of the mode and stored factors. So if an added column is exactly 0 for this mode, then its row and column in T are exactly 0. `cells/block_leaves.py:417-420` leaves such columns out, after a test of the high words. In the second way the program computes the centre of S at that diagonal as exactly 0, because every product and correction there is taken with exact zeros (by reading; no contract of (B) states it). Then the diagonal of the pair there is at most −2⁻⁶⁰⁰, that test fails, nothing in `run` catches the failure, and there is no result. From the enclosures alone one gets only that the diagonal there is at most 0.

Several keys share one batch. The caller only copies from it (:408 there). The fault word is read at `cells/block_leaves.py:435`, before the results are recorded (:436-439), and in the second way also in `eliminate_front`. If a test fails, the whole table is lost and all blocks of the group fail (:394-397 there). The branch :546-550 has no claim and is not taken.

**Computes.** For each size, in groups of as many ω as fit:
1. D ⊇ ω²C₂ − F_uu − ω(C_u+C_u\*); L, eps from `inverse_factor`, tested (eps < 10⁻⁶).
2. Z = L(F_uz+ωC_z), S = A + Z\*Z − eps·Z\*Z.
3. L, eps for the ξξ block of S, with `refine`; Z = L·S_ξx, S' = S_xx − Z\*Z − 2eps·Z\*Z.
4. *First way:* eps < 10⁻¹⁷ (:528; "not a number" is false). S' is the result.
5. *Second way:* a pair below S (`form_below_ball`), then `eliminate_front` for the ξ, with the test at :539 that no pivot was raised. Its pair replaces the entry, with radius 0.

**Why.** D⁻¹ ≥ L\*L/(1+eps) ≥ (1−eps)L\*L, so S ≤ A + B\*D⁻¹B, which is the supremum over u. For the ξ: S_ξξ⁻¹ ≤ L\*L/(1−eps) ≤ (1+2eps)L\*L for eps ≤ ½, so S' ≤ S_xx − S_ξx\*S_ξξ⁻¹S_ξx, the infimum over ξ. An infimum of a smaller form is smaller.
*The sum.* For fixed x and κ the member forms have no ξ or u in common, and by 1 each inf_ξ sup_u w\*M_nw is finite. So their sum is inf_ξ sup_u w\*M(ω)w, by conclusion 4 of `__init__`, and this is ≤ inf_ξ sup_u inf_y q_ω by conclusion 1 there.

**In Lean.** `FrequencyForm.blocks.contract` (`cells/FrequencyFormProofs.lean`) concludes 1 and 2 for each member of one batch, each with its own ω, and the zero row and column of the first way. The sum over the modes is `blocks.sum_over_modes`, and `blocks.sum_after_init` (`cells/FrequencyFormSum.lean`) joins it with `__init__` for a batch of one member. For the second way `blocks.second_diagonal_le` and `blocks.zero_column_le` (`cells/FrequencyFormSecond.lean`) give −2⁻⁶⁰⁰ if the stored centre there is ≤ 0, and else only T_jj ≤ 0. The calls of `short_product_batch` (with and without the adjoint) and of `evaluate` for D, Bu and S have their theorems (`Common/MatrixCallsBatch.lean`, `cells/FrequencyFormCalls.lean`). It also concludes that the diagonal of S, with imaginary words set to 0, encloses that of T in the weak sense. Not in Lean: the loops over size classes and groups, the repetition of ω over the rows and the order of `omegas`, the returned table, the reports. Assumptions that no theorem supplies: the sizes n + 256 < 2³² for the number n of unknowns (ξ, x, κ) of a member, and at most 2²⁰ ξ unknowns and 2²⁰ rows (memory; no line tests them); `BackendFits` (by reading); at least one ξ unknown in the second way; F° without entries between two modes (`assemble`, conclusion 5, page only); for the sum also that each unknown besides κ and each row belongs to exactly one mode, that κ stands last in each, and that the columns `ix_x` of V'' are unknowns of the same mode (from `assemble`, by reading); `frexp`, `clamp` (L11, L6) and `OutsideFactsV5`. No run of `blocks` without a report is shown.

**Used by.** `cells/block_leaves.py:393`.

**Open.** Nothing.

## `FormTail._finish_form` (lines 560-609)

*The list calls this glue. It is the only supplier of the assumptions of `eliminate_y` and `FrequencyForm.__init__`, so it gets a contract.*

**Assumes.** All from the caller, `CellForm.assemble` (`cells/cell_form.py:1265`, the only call):
- F, Fy, Hyy enclose a form as in `eliminate_y`: F° and each H_i Hermitian, valid at least in the lower triangle. *Contract of `assemble` (section `_CellFormPart4.assemble`), conclusions 1 to 3, `Audit/cells/cell_form.md`. No test.*
- `y_touch[i]` names every mode ('x') and every list of rows ('t') in whose columns G_i is not exactly 0, besides the added columns. *The writers of Fy are `cells/cell_form.py:189-192, 206-207, 214, 253-255, 558-559, 1092, 1510-1514` and `cells/band_closing.py:519` with 485-486. They were read: each names its columns or writes only added columns. Contract of `assemble` (section `_CellFormPart4.assemble`), conclusions 1 to 3, `Audit/cells/cell_form.md`; for the writer in `cells/band_closing.py` the contract of `Closings.close_sources`, conclusions 3 and 6. No test.*
- `ix_x`, `ix_rows`, `n_x`, `n_cols`, `off_xi` describe the order (ξ of all own modes, x of all own modes, κ, rows). *`cells/cell_form.py:1361-1375`.*
- In part "A" every entry of Hyy is empty and there are no added columns. *`cells/cell_form.py:1330, 1479`.*

**Concludes.** The certified calls take three ways:
1. *Part "A"* (:570-583): returns F, the strips G_i, Hyy, the touch lists in positions of own modes, the shares as texts, and the sorted column lists. The lists contain all columns where G_i is not exactly 0. If a touched mode is not an own mode, the library raises an error.
2. *Frequency form* (:596-604): after the test that all own modes have ω = 0 and rows and that all modes have a reference frequency, it returns the `FrequencyForm`. Its assumptions hold.
3. *Otherwise* (:606-609): returns the pair of `eliminate_y` and a table of offsets: `n_xi`, `off_x`, `off_xi`, `off_rows`, `n_x`, `n_all`. The first `n_xi` unknowns are the ξ, the last n_x − (last entry of `off_x`) are the added columns.

Fields changed: many stores of the form are emptied (:561-567, :585-593); F and Fy are given away. The form object cannot be used again.

**Computes.** Nothing with matrix entries.

**Why.** All lists run over the own modes in the same order, so position p means the same mode in Fy, Hyy, the touch lists and `own`.

The first two assumptions are the ones that carry most, and no line of the program tests them.

**Used by.** `cells/cell_form.py:1265`. From there `cells/block_leaves.py:334`, `cells/block_zero.py:402`, `cells/cell_form.py:1479`.

**Open.** Nothing.

## Other functions

| function | lines | class | remark |
|---|---|---|---|
| `_diag` | 21-22 | glue | the diagonal of a matrix or batch, a view |
| `_card_eye` | 31-32 | glue | identity matrix, exact |
| `_card_zeros` | 35-36 | glue | zero array, exact |
| `_equilibrate` | 39-41 | proposal | scales the input of a factorisation; decided by the tests :187, :216, :298, :528 |
| `park_snapshot.keep` | 72-75 | part | of `park_snapshot`: copies one array |
| `_MappedBytes.__init__` | 88-91 | glue | describes host memory to the library; tested at :105 |
| `eliminate_y.exact_ball` | 206-207 | part | of `eliminate_y`: a pair as a ball with radius 0 |
| `inverse_factor.residual` | 275-281 | part | of `inverse_factor`: LXL\* − I in balls |
| `FrequencyForm.__init__.clone` | 382-383 | part | of `__init__`: copies a block |
| `FrequencyForm.__init__.clone_t` | 385-386 | part | of `__init__`: copies a block, transposed |
| `FrequencyForm.__init__.gather` | 407-408 | part | of `__init__`: picks rows and columns for a batch |
| `FrequencyForm.block.dg` | 443-444 | part | of `block`: diagonal of the centres, for scales only |
| `FrequencyForm.blocks.col` | 513-514 | part | of `blocks`: one exact number for each member |
