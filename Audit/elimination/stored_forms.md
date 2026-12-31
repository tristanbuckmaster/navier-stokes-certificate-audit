# elimination/stored_forms.py

This file stores a Hermitian matrix S of order n as integers, so that large eliminations need less memory and every copy can be checked.
With D = diag(2^(e_i)) the *stored form* stands for the matrix D(2⁻⁹²·N − diag(s))D. N is Hermitian; of N only the lower triangle is kept, one integer of 96 bits for each real and each imaginary part. The numbers e_i are integers. The numbers s_i ≥ 0 are *losses*: they pay for all rounding, so that the stored form lies below the exact matrix.
The columns are cut into *panels*. The rows are shared among the cards: row i belongs to the card number ⌊id_i/32⌋ mod (number of cards), where id_i is the number of the unknown (line 117). A checksum of all words modulo 2⁶⁴ goes with the form.
The file makes stored forms from doubles, adds them into a matrix, renames their unknowns, and writes and reads them. It also forms products of stored factors modulo small numbers.
The results go to `elimination/numeric.py`, `elimination/factor.py`, `elimination/block.py` and `assembly/final_system.py`.

## Words used on this page

- **Numbers.** u = 2⁻⁵³. RN rounds to nearest, RU upwards. y(x) is the integer nearest to x, ties to the even one. A *pair* (h, l) of doubles stands for h + l. In a complex matrix h and l are complex, and the real and the imaginary part are treated as two numbers; "each part" means each of them. cx is 1 for complex and 0 for real matrices.
- **Words of a row.** An integer N with |N| < 2⁹⁵ is stored as N + 2⁹⁵ in three words of 32 bits, the lowest first. A row of a panel with W places (W is the number of columns, rounded up to a multiple of 4) has 3(cx+1) blocks of W words: first the three words of all real parts, then those of the imaginary parts.
- **Kernel** = a program on the card. **Stream** = a queue of kernels; those on one stream run one after the other. The *main stream* is the one on which the caller works. `elimination/factor.py` has three *side streams* (677). An *event* lets one stream wait for a point in another.
- **Losses.** On this page a loss is a number s_i or λ_i that is taken off the diagonal. It is not the λ(X) of `Audit/Common/Words.md`, section 3 (lost very small numbers); those are paid here by least amounts such as 2⁻⁹⁰⁰.
- **Fault word** = a 32-bit integer on the card. A kernel whose test fails sets a bit in it by an atomic operation. "**No report**" means: the call has set no bit. A result may be used only then. There is a second word, called `'torch'`, which is written from Python only, always on the main stream.
- **Plan**, **channel**, **kind**, `channel_table`: see the page of `arith/residue_product.py`. Here the plan is always the one for 180 bits. By an own computation it has 25 channels and L = 6 digits for real, 58 channels and L = 5 for complex matrices.
- **A failed test** (or an error code of a kernel, `ensure_ok`) raises an exception, and the call returns nothing. Matrices that were being overwritten may be half new. Two kinds of exceptions matter here. `ArithmeticFault` is raised by `require_equal` and `check_flags`: `elimination/factor.py:637-641` and lines 417-420 give the memory back and hand it on, and `elimination/numeric.py:346-354` clears both words and starts the front again from its parts, if its kind is `'fault_word'` (or `'surplus'`). `CheckFailed` is raised by `require`; it is not caught in `elimination/`. So for `CheckFailed`, for other kinds, and after too many attempts, the piece of work ends as failed (`driver/worker.py:401-409`). In no case is anything of the failed call used.
- The kernels have their contracts on the page of `elimination/kernels/factor.cu`. Here stands what the callers of the Python functions get.

## `Ranks.reduce_sum` (lines 119-122)

**Assumes.**
- All cards of the group make the same calls in the same order, with tensors of the same type and length. *Caller, by reading:* the calls stand in code that every card runs with the same list of fronts. Where a decision on the way depends on numbers, these are the same on all cards.
- The sum over the cards replaces the tensor on every card; it is the same on all cards, bit by bit; later work on the current stream waits for it. *Specification: PyTorch, `all_reduce`; its documents (2.9) also promise the same bits on all cards (`Audit/Common/Assumptions.md`, section 8, N5).* The order of the additions is not known.
- Sums of integers stay in their range, or are meant modulo 2⁶⁴. *Caller:* checksums, meant modulo 2⁶⁴: lines 522, 681, 853; `elimination/factor.py:1145`, 1159; `assembly/final_system.py:190`. In `elimination/factor.py:962` (exponents) and `assembly/final_system.py:232` (words) each place is filled by one card, the owner of the row, and is 0 on the others.

**Concludes.** One output: the tensor itself, overwritten. With one card nothing happens. With several cards it holds, on every card,
1. the exact sum, for integers;
2. the exact sum, for doubles, if at each place at most one card has a number other than 0;
3. for doubles a_1, …, a_G ≥ 0 the sum with G − 1 rounded additions in some order. So the exact sum is at most the result times (1 + 2u)^(G−1), if nothing overflows.

Point 2 is used at line 763 (the diagonal pieces are disjoint, test 736) and in `elimination/factor.py:1158` and 1170 (each entry comes from the owner of its row). Point 3 is used at line 753, where the factor 1 + 2⁻⁵¹·(number of pieces + G + 2) pays, and in `elimination/factor.py:1136`, where line 1139 of that file pays. The calls at 763 and in `elimination/factor.py:879`, 962, 1170 do not use the returned value; they need the change in place.

**Computes.** The sum over all cards, entry by entry.

**Why.** Points 1 and 2 have no rounding: a + 0 = a. Point 3: for a, b ≥ 0, a + b ≤ RN(a+b)·(1 + 2u), also for very small numbers, where the sum is exact.

**Used by.** Lines 522, 681, 753, 763, 853, 1007 (self-test only); `elimination/factor.py:879`, 962, 1136, 1145, 1158, 1159, 1170; `assembly/final_system.py:190`, 192, 232, 244. Two of these need nothing: `elimination/factor.py:879` makes a proposal for scales, and `assembly/final_system.py:244` only waits for the other cards. `assembly/final_system.py:192` feeds a test that can only refuse.

**Open.** Nothing.

## `Ranks.require_equal` (lines 128-134)

**Assumes.**
- The tensor t has integer entries, and the same length and type on all cards. *Caller:* `elimination/numeric.py:233` and `elimination/factor.py:680`, 964: 32-bit exponents, one for each unknown of the front. `elimination/factor.py:859`: 64-bit numbers 0 or 1, one for each column of the block.
- No entry is the smallest integer of its type, because its negative wraps around. With 5 on one card and −2³¹ on the other the test would pass. *Caller:* exponents of doubles and sums of a few of them are far from −2³¹; signs are 0 or 1.
- The maximum over the cards is exact and the same on all cards. *Specification: PyTorch, `all_reduce`; `Audit/Common/Assumptions.md`, section 8, N5.*

**Concludes.** Nothing is returned, t is not changed, no bit is set. If the call returns, t is equal on all cards, entry by entry. Otherwise it raises `ArithmeticFault` of the kind `'ranks'`, on every card. `elimination/numeric.py:350` does not repeat this kind; the piece of work ends as failed. With one card there is nothing to compare.

**Computes.** M = max over the cards of t, and m = max over the cards of −t. The test is M = −m at every place.

**Why.** −m is the minimum of t over the cards. Maximum and minimum are equal exactly if all values are equal. All cards see the same M and m, so they decide in the same way.

**Used by.** `elimination/numeric.py:233`; `elimination/factor.py:680`, 859, 964. The equal exponents are needed because each card scales its own rows with them, and all these rows belong to one matrix.

**Open.** Nothing.

## `Ranks.check_flags` (lines 136-141)

**Assumes.**
- The kernels whose reports are wanted were started on the current stream, or on a stream for which the current stream waits. *Caller:*
  - lines 523 and 854, `elimination/block.py:345`, `assembly/final_system.py:196`: only the current stream calculates. The streams of the reading threads (`elimination/block.py:271-309`) copy leaves and unfold triangles; they write no fault word.
  - `elimination/factor.py:848` and 969: each load of a pass is waited for at 608, through 791 and 915. Each check of stored rows is waited for at 502; every request is taken once (805-807, 874, 880, 933, 940).
  - `elimination/factor.py:1147`: the main stream waits at 1060 for the matrix of each pass, at 1102 for the whole side stream, at 502 for the checks (1047, 1052, 1119).
- All cards make this call at the same point. *Caller:* the places above are reached by every card, also by one without rows.
- The maximum over the cards is the same on all cards, and the current stream waits for it. *Specification: PyTorch, `all_reduce`; `Audit/Common/Assumptions.md`, section 8, N5.* The words are ≥ 0, since the bits in use are 1, 2, 4, 8, 16, 32.
- No bit is erased between its setting and this call. For the calls at `elimination/factor.py:848` and 969, where side streams have worked: *by reading, `Audit/Common/Assumptions.md`, section 8, N27 (e)*.

**Concludes.** Nothing is returned.
1. If the call returns, on any card, then on every card both words were 0 when they were read. So no kernel of the first assumption, on any card, has reported a failure since the words were last cleared, and all tests written with `_flag_unless` (`elimination/factor.py:617-620`) have held.
2. Otherwise it raises `ArithmeticFault` of the kind `'fault_word'`, on every card. One word is then 0 again; others can keep their bits. So whoever goes on after the exception must clear them. This is done at `elimination/factor.py:638` and `elimination/numeric.py:354`.

Changed: with several cards the `'torch'` word becomes the maximum over the cards of (shared word or `'torch'` word). In the second case one word is set to 0.

After the exception: the calls through `elimination/numeric.py:313` and 339 are repeated from the parts of the front. The calls through `elimination/numeric.py:172`, 176, 296, `elimination/block.py:343-345` and `assembly/final_system.py:186`, 196, 204, 568, 573 are not repeated; there the piece of work ends as failed.

**Computes.** On each card w = (shared word) or (`'torch'` word), bit by bit; then the maximum of w over the cards; then `raise_if_fault`.

**Why.** The maximum of numbers ≥ 0 is 0 exactly if all are 0. If it is not 0, the `'torch'` word is not 0 on any card, so `raise_if_fault` raises on each. If it is 0, the shared word was 0 on each card too.

**Used by.** Lines 523, 854; `elimination/factor.py:848`, 969, 1147; `elimination/block.py:345`; `assembly/final_system.py:196`.

**Open.** Nothing.

## `pack_rows` (lines 267-276)

**Assumes.** The rows of the pair (h, l) are the rows of `H` and `L`, or the rows named in `rows`. s is the number of binary places, 2^rb the bound.
- `H` and `L` have the same strides, and neighbouring columns are neighbours in memory. *Test: line 271.*
- `H` and `L` have the same type, and no conjugation is pending. *Caller:* line 516 and `elimination/factor.py:405`, 1093 pass two halves of one new tensor, or matrices made complete before (`elimination/block.py:343`, `assembly/final_system.py:568`).
- s = 92, rb = 94, or s = rb = 90. *Caller:* lines 517 and `elimination/factor.py:1094`; `elimination/factor.py:405` with 844, 958, where `bits` is 90 (`elimination/numeric.py:28`, 314). The kernel needs s in the range of exponents and rb ≤ 94.
- The memory for the result has `row_words` words for each row, and `row_words` ≥ 3(cx+1)·`words`, plus 4 if a check is stored. *Caller:* line 514; `elimination/factor.py:360`, 394, 772, 908; `elimination/factor.py:1002`, 1084-1090.
- `col_hash` is given for all columns; `row_hash` too if a checksum is wanted. *Caller:* all three. (The program reads `col_hash` in every case.)
- With `lim`: one number for each row, starting at the first row handed over. *Caller:* line 517; `elimination/factor.py:404-406`, 1094.

**Concludes.** For row i let n_i be the number of its columns to be stored: all columns, or `lim`_i − `lim0`, cut to the range from 0 to the number of columns. Outputs: the words, the check of each row, the checksum. If there is no report (bit 4), then for each part:
1. for j < n_i the stored integer N_ij satisfies |N_ij − (h_ij + l_ij)·2^s| ≤ 1; with `exact` it is equal;
2. |h_ij·2^s| ≤ 2^rb, |l_ij·2^s| ≤ 2^(rb−1) and |N_ij| < 2⁹⁵. So |h_ij| ≤ 4 for s = 92 and ≤ 1 for s = 90, and all these numbers are finite;
3. for n_i ≤ j < `words` the stored integer is 0;
4. with `tail`, two words at that place hold c_i = `key`_i + σ_i mod 2⁶⁴, where σ_i = Σ_j (hash of column j)·(hash of the words of entry j), over j < n_i. The two words after them are not written; nobody reads them;
5. with `checksum`, Σ_i `row_hash`_i·σ_i is added to it modulo 2⁶⁴.

If a number is infinite, not a number, or too large, or if `exact` fails, there is a report and nothing is claimed. All three calls run on the main stream. So their reports are not lost, and they are read at line 523 and at `elimination/factor.py:848`, 969, 1147. If there is no row, nothing happens.

**Computes.** N = y(h·2^s) + y(l·2^s), in exact integers. With `exact` both roundings must change nothing.

**Why.** Scaling by 2^s with s > 0 is exact, or it overflows and is reported. Two roundings give at most 1/2 each. 2^rb + 2^(rb−1) ≤ 1.5·2⁹⁴ < 2⁹⁵. If |h·2^s| ≥ 2⁵² it is an integer, so the bound on y is a bound on h·2^s.

**Used by.** Line 516 (`_pack_form`), `elimination/factor.py:405` (`FactorStore.store`, called at 844 and 958), `elimination/factor.py:1093` (`PackedFront.schur_complement`). The first and the third pay for point 1 with n(cx+1)·2⁻⁹² in the losses (lines 489-490; `elimination/factor.py:1157`). The second needs equality: the factor whose products were formed must be the factor that is stored.

**Open.** Nothing.

## `unpack_rows` (lines 279-287)

There is no test in the function itself. All shapes come from the callers.

**Assumes.** M rows with N columns are read. Row i goes to row r_i = `row_map`_i − `row0` (or i), column j to column c_j = `col_map`_j − `col0` (or j).
- The words are stored as described above, one row every `row_words` words, `words` places in a block. Row i is read at place `src_rows`_i, or at place i if this list is not given. *Caller of the list:* `elimination/factor.py:881`, 944, from `FactorStore.gather_map` (374-389): its section concludes that it names the row of position i (for several cards it rests on an assignment of NumPy with a repeated index, `elimination/factor.py:384`, which the source of NumPy 2.5.5 settles; `Audit/Common/Assumptions.md`, section 8, N14), and `RowFeed._issue`, conclusion 1, hands it on. The limits, exponents and `row_map` are counted by i, not by the place. *Caller of the words:* line 591, from the layout of the form (584-590); 1002; `assembly/final_system.py:120-124`, 127, where 122 tests the size of the panel; `elimination/factor.py:875`, 881, 944, 1120, from `RowFeed.next`. Every 96-bit word is allowed.
- The words and the target are both real or both complex. The kernel takes the type from the target (283), and **no line tests that the words fit.** *Caller:* line 591: the assumption of the same name under `Addend.add_into`, with its suppliers. 1002: the target gets the type of the form. `assembly/final_system.py:122` tests the size of the panel. In `elimination/factor.py` the factor and the targets get the type of the front (654, 663, 674).
- `L` has the layout of `H`; both are contiguous in the rows. *Caller:* all of them pass two halves of one new tensor. At `elimination/factor.py:875`, 881 there is no `L`, and `add` is 0.
- All r_i are different, all c_j are different, and all places lie inside the target. *Caller:* line 591: *tests* 538 and 542 and the search at 565-566. In 1002 and at `assembly/final_system.py:127` the maps are strictly increasing. In the other calls there are no maps, and the target has the size of a tile.
- The exponents E_ij = `row_exp`_i + `col_exp`_j − s are formed in 32 bits without wrap. *Caller:* line 591: conclusion 2 of `Addend.set_units` (555-558). `assembly/final_system.py:127`: *test* 93. In the other calls there are no exponents, and E = −90.
- With `add`, each entry (h₀, l₀) of the target has |h₀| ≤ 2⁹⁰⁰ and |l₀| ≤ u|h₀| in each part. *Caller:* the target is 0 before the first call (`elimination/numeric.py:235`; `elimination/factor.py:597`, 1035; `assembly/final_system.py:125`; line 995). Each call here adds numbers below 2⁷⁰⁰, and each call of `add_leaf_block` numbers below 10²⁰⁰; both keep |l| ≤ u|h|. So the bounds hold for any possible number of calls.
- With `checksum`, `row_hash` and `col_hash` belong to the rows and columns of the target. *Caller:* lines 594-595; `assembly/final_system.py:133`.
- With `amax`, its entries are bit patterns of doubles ≥ 0. *Caller:* they start as 0 (`elimination/numeric.py:236`, `elimination/factor.py:687`, 1011) and are changed by this function and `add_leaf_block` only, until the assembly is done.

**Concludes.** Let n_i be as for `pack_rows`, N_ij the integer that is stored, and v_ij = N_ij·2^(E_ij), for each part. Outputs: the target, `amax`, `checksum`. If there is no report (bit 4):
1. The pair x = RN(v_ij), y = v_ij − x is formed without error, and |y| ≤ u|x|.
2. Without `add` the target entry (i, j) becomes (x, y) for j < n_i and (0, 0) for the other j < N. Without `L` only x is kept.
3. With `add`, for j < n_i, the new entry (h', l') satisfies |h' + l' − (h₀ + l₀ + v_ij)| ≤ 3u²(1+4u)·(|h₀| + |x|) and |l'| ≤ u|h'|. If the target was 0, there is no error. All other entries stay.
4. With `amax`, the entry of row r_i is afterwards at least its old value and at least the sum over the parts of |h₀| + |x|, for each entry of the row that was added.
5. With `checksum`, Σ_i (hash of row r_i)·σ_i is added to it modulo 2⁶⁴, with σ_i as in `pack_rows`. So the same words with the same hashes give the same sum as at the time of packing. A change of one single word always changes the sum, since all multipliers are odd; for several words this is not claimed.

If some E_ij is outside −700..600, there is a report. The kernel then puts 1 in place of 2^(E_ij) and goes on, so the matrix is wrong. This also happens where N_ij = 0; there it does no harm but still refuses.

**Computes.** The word N is cut as N = A·2⁴³ + B with 0 ≤ B < 2⁴³ and |A| ≤ 2⁵²; x and y are the rounded sum of the two parts and its error, times 2^(E_ij). The addition of two pairs takes four exact sums and two rounded ones.

**Why.** A·2⁴³ and B are doubles, so the sum with its error is exact; the scaling keeps all bits, since the parts are integers and the exponent is at least −700. In the addition the two rounded sums have terms of at most (2u + u²)T and (u + O(u²))T, T = |h₀| + |x|. Their errors are at most (2u² + u³)T and (u² + O(u³))T; this is what `extend_add` concludes on the page of the kernels. If h₀ = l₀ = 0, both are exact.

**Used by.** Line 591 (`Addend.add_into`: `elimination/numeric.py:246` on the main stream, `elimination/factor.py:599` and 1038 on a side stream), 1002 (`form_to_dense`, self-test only); `elimination/factor.py:875`, 881 (proposals for scales), 944 (the diagonal block of the factor, exact), 1120 (test with random vectors); `assembly/final_system.py:127`.

**Open.** Nothing.

## `add_leaf_block` (lines 296-303)

**Assumes.** The leaf is the pair (`H`, `L`) of order m; `L` may be missing and is then 0. The target is the pair (`Mh`, `Ml`) of order n. t_i is the place of row i, x_i its exponent.
- The target is square, contiguous, and of the type of the leaf. *Test: line 298.* `Ml` has the same layout. *Caller:* `elimination/numeric.py:235`, 243.
- `H` and `L` are m × m, contiguous, without pending conjugation, with m = number of places. *Caller:* `elimination/numeric.py:183-188`.
- The places t_i are different and lie in 0..n−1, and place t_i belongs to the unknown of row i. *Caller:* `elimination/numeric.py:194-195`, 200 finds the places by a search and does not test them. The supplier is `symbolic_fronts` (page `elimination/symbolic.md`): the numbers in a leaf are different (test `elimination/symbolic.py:48`), the places are one to one (conclusion 1), those of a front increase strictly (2), and a front holds all unknowns of its leaves (3). The lists are also tested in full by `check_elimination_order` (`assembly/index_checks.py:1616-1675`; for the blocks only after the run). For `elimination/numeric.py:295` the front is the sorted leaf itself.
- The sums x_i + x_j do not leave 32 bits. *Caller:* they are exponents of doubles, or taken from stored forms (`elimination/numeric.py:209-231`, 242).
- Each target entry (h₀, l₀) in the lower triangle has |h₀| ≤ 2⁹⁰⁰ and |l₀| ≤ u|h₀| in each part; `amax` holds bit patterns of doubles ≥ 0. *Caller:* both start as 0 (`elimination/numeric.py:235-236`); afterwards by the conclusions here, since each call adds numbers below 10²⁰⁰.
- Let g = 2^(max(x_i+x_j, 0) − 1074) for the entry (i, j). The old target numbers h₀, l₀ at its place are integer multiples of g. *Caller:* the target starts as 0; all leaves are added before the first stored form (`elimination/numeric.py:241-246`); x_i is minus the exponent of the target row t_i (242), so at one place g is the same for all leaves; and the new numbers are again multiples of g. The first three points are conclusion 5 of `eliminate_fronts.assemble` (`elimination/numeric.md`). The assumption is needed because the test of l allows |l| ≤ RU(u|h|), which for |h| < 2⁻⁹⁶⁹ can be much more than u|h|. Without it point 2 below is false: h = l = 2⁻¹⁰⁷⁴, x_i + x_j = 298 and h₀ = 2⁻⁸⁰⁶(1 + 2⁻⁵²), l₀ = 0 pass all tests, and the error is about 2²⁴·u²·(|h₀| + 2^(x_i+x_j)|h|).
- Nothing is assumed about the numbers in the leaf.

**Concludes.** Let A be the Hermitian matrix whose lower triangle is that of `H` + `L`. Outputs: target and `amax`. If there is no report (bit 4):
1. The diagonal of A is real. For i ≥ j each number h of the leaf is finite, |h|·2^(x_i+x_j) < 10²⁰⁰, and |l| ≤ RU(u|h|).
2. For p > q or p = q, with p = t_i, q = t_j, the target entry (p, q) becomes (h', l') with |h' + l' − (h₀ + l₀ + 2^(x_i+x_j)·A_ij)| ≤ 3u²(1+4u)·(|h₀| + 2^(x_i+x_j)|h|) in each part, h the first number of the leaf entry, and |l'| ≤ u|h'|. h' and l' are multiples of g. If the target was 0, there is no error. For i > j with t_i < t_j the entry (t_j, t_i) is changed, with the conjugate of A_ij.
3. All other entries stay, in particular those above the diagonal.
4. A diagonal that was real stays real.
5. `amax` at the larger of the two places never gets smaller. Afterwards (1 + 2⁻²⁰) times it is at least the sum over the parts of |h₀| + 2^(x_i+x_j)|h|. The factor is there because the kernel reads the old maximum without an atomic operation (page of `add_lower`); the callers pay with 4u² in place of 3u² (`elimination/numeric.py:335`, `elimination/factor.py:1280`).

The upper triangle of the leaf is not read. That it fits to the lower one is not tested and not needed: the claim is about A.

**Computes.** Each number of the lower triangle times 2^(x_i+x_j), with the sign changed in the imaginary part where conjugated; then the sum of two pairs as in `unpack_rows`. Bit 4 is set if x_i + x_j is outside −600..600, if a scaled number is not below 10²⁰⁰, if a number that is not 0 falls below 10⁻²⁸⁰, if |l| > RU(u|h|), or if the diagonal has an imaginary part. A number that is not a number fails too.

**Why.** Between 10⁻²⁸⁰ and 10²⁰⁰ the scaling is exact, and 0 stays 0. The test gives |l|·2^(x_i+x_j) ≤ u|h|·2^(x_i+x_j) + g. All numbers are multiples of g, so a rounded sum loses something only if it is above 2⁵³g; then |h₀| + 2^(x_i+x_j)|h| is about 2¹⁰⁵g or more, and the extra g is paid by 4u (`extend_add`, page of the kernels). Different pairs i ≥ j go to different places of the lower triangle, since the t_i are different; so no two threads write to the same entry.

**Used by.** `elimination/numeric.py:242`, in `assemble`, for each leaf that is not a stored form (called at 295 and 318). It runs on the main stream. The report is read at `elimination/factor.py:1291` when the front is eliminated as a dense matrix, or at line 523 when it is packed. `amax` enters the error of the assembly (`elimination/numeric.py:250`, 335).

**Open.** Nothing.

## `_residue_tile` (lines 306-339)

This is `residue_products` of `arith/residue_product.py` with two changes: the result starts at a given column, and tiles beyond a limit can be left out. It runs under the name `_residue_gemm` (342).

**Assumes.** One run handles one channel and one tile of 128 × 256 entries. a_ik and b_jk are the remainders of the factors in this channel, p is its modulus.
- The number K of terms is a multiple of 128 and at most 130944. *Test: line 360, with the padding to multiples of 128 at line 393 or in `to_integers`.*
- All remainders lie in −128..127. *They are signed bytes;* also after a change of sign (`elimination/factor.py:155-163`): the byte −128, which would stay −128, occurs only for p = 256, where −128 ≡ 128.
- The table is as `channel_table` concludes. *Caller:* line 364.
- With `ADD` the tile holds numbers in 0..p−1 from the start before. *Caller:* `accumulate`, by the order of its calls.
- With `LIMITED` there is one limit for each row of tiles. *Caller:* line 369, `elimination/factor.py:623-628`. Without it, `lim` is not read.
- The number of a row, channel · rows + row, is below 2³¹. *Memory:* a row has at least 128 bytes, so 2³¹ rows would need 2.7·10¹¹ bytes in one array.
- Sums of products of signed bytes are exact as long as they stay in 32 bits; the upper half of a 32-bit product is exact; positions in memory are formed with 64 bits. *Specification: `Audit/Common/Assumptions.md`, section 1 for the upper half; section 8, L13 for the sums and the positions; source of Triton 3.5.1 and documents of NVIDIA.* Positions above 2³² occur: in the complex case with one card, 58 channels × 20480 rows × 4096 columns are 4.87·10⁹ bytes (`elimination/numeric.py:73` allows 20480 rows in one pass).

**Concludes.** The only output is the result matrix, bytes in 0..p−1. For i, j in the tile (i counted from its first row, j from the column c₀ + 256·(number of the tile in its row)), entry (i, j) becomes ≡ Σ_{k<K} a_ik b_jk mod p, plus the old entry with `ADD`. Each tile is handled by exactly one run. With `LIMITED` a tile is left out if its first column is at or beyond the limit of its row of tiles; its bytes stay as they were and can be anything. No bit is set.

**Computes.** s = Σ a_ik b_jk in 32-bit integers; x = s + t_p with the number t_p of the table; r = x − ⌊x·⌊2³²/p⌋/2³²⌋·p; r is replaced by r − p if r ≥ p. With `ADD` the old byte is added and p is taken off again if needed.

**Why.** |s| ≤ 130944·2¹⁴ = 2145386496 < 2³¹. So s is exact and 0 < x < 2³²; the rest is as for `residue_products`. The tiles are numbered in groups of eight rows of tiles. The remainder and the quotient by the number of rows in the group give each pair (row, column) of tiles once.

**Used by.** `ResidueSum.accumulate` (line 366).

**Open.** Nothing.

## `ResidueSum.accumulate` (lines 358-372)

A `ResidueSum` stands for an M × N matrix of integers, given by its remainders in all channels. Several calls add up the products of the parts ("chunks") of two long factors. `__init__` (348-356) rounds M up to M' (a multiple of 128) and N to N' (a multiple of 256) and takes its place in the memory it is given; if that is too small, it raises an error.

**Assumes.** r_ik and r'_jk are the integers of the two factors in this chunk, `col0` = c₀.
- Both factors have the same padded inner length ≤ 131056, the first has M rows, c₀ is a multiple of 256, and c₀ + (rows of the second) ≤ N'. *Test: lines 360-361.*
- Both have the same true inner length. This is not tested. *Caller:* it is the width of chunk number cq in both: `elimination/factor.py:805`, 809; 935, 938; 1049, 1054.
- Both factors and this object have the same plan. This is not tested. *Caller:* `elimination/factor.py:673` makes one plan; it is used at 764, 896, 974 and at 168.
- The remainders are as `packed_residues` or `to_integers` concludes, the second factor with conjugate. *Caller:* the same lines; for `elimination/factor.py:938` through `residues_of` (165-175), whose limit of 65536 rows is, for the last system, *taken for granted ([glue]: `Audit/Common/Assumptions.md`, section 8, N27 (f))*.
- `first` holds for the first chunk and for no other, for each c₀. *Caller:* `elimination/factor.py:812`, 939, 1057: the test is cq = 0.
- With `tile_lim`: the number for each 128 rows is at least the limit of each of these rows, and it is the same in all calls for one object. *Caller:* `elimination/factor.py:623-628` takes the limit of the last row, and the limits increase with the row (794, 1028).
- The calls for one object run on one stream, and nobody else writes to its memory. *Caller:* main stream; the memory is used again only after `reconstruct`. That Triton starts its kernel on this stream: *specification, `Audit/Common/Assumptions.md`, section 8, L18.*

**Concludes.** One output, the bytes of the object. After the calls for the chunks 0, …, J − 1 and one c₀: for each modulus p, each i < M and each j with c₀ ≤ j < c₀ + (rows of the second factor), and j below the limit of row i if there is one, the bytes at (i, j) are numbers r with 0 ≤ r < p. They stand for the entry
N_ij + iN'_ij = Σ over the chunks and k of r_ik · conj(r'_(j−c₀)k)
as follows, mod p (this is what `accumulate_digits` assumes):
- kind 0: r ≡ N_ij;
- kind 1: r₀ ≡ N_ij + jN'_ij and r₁ ≡ N_ij − jN'_ij, where j² ≡ −1;
- kind 2: N_ij ≡ r₀ − r₁ and N'_ij ≡ r₂ − r₀ − r₁. Here the three bytes are **not** N, N', N + N' as for a factor.

 Places in the padding and beyond the limits can hold anything. No bit is set.

**Computes.** The sum of the matrix products, channel by channel, modulo p.

**Why.** `_residue_tile` gives the products and sums in each channel. For kind 1 the map N + iN' → N ± jN' respects sums and products mod p; for kind 2, with a + ib and c + id (the conjugate is already taken in the second factor), the channels add up ac, bd and (a+b)(c+d); so r₀ − r₁ is the real part and r₂ − r₀ − r₁ the imaginary part. If a tile is left out, its first column is at or beyond the limits of all its rows, so none of its entries is claimed.

**Used by.** `elimination/factor.py:812`, 938, 1057. Then `reconstruct` uses the bytes.

**Open.** Nothing.

## `ResidueSum.reconstruct` (lines 374-383)

**Assumes.** b is the number of binary places of the factors; `alpha` is a factor in front.
- `H` is M × N, `L` has the same strides, neighbouring columns are neighbours in memory, and 2b is at most the number of bits of the plan. *Test: lines 378-379.* The number of digits of the plan is 4, 5 or 6. *Test:* `elimination/kernels/factor.cu:527-532`, by the error code.
- `alpha` is −1. *Caller:* the constant in all three calls. b = 90 (`elimination/numeric.py:28`, 314).
- The bytes are as `accumulate` concludes, for all i < M, j < N below the limit of row i. *Caller:* `elimination/factor.py:804-814`; 932-943; 1042-1064. The limits here are the ones from which `tile_lim` was made (803, 1030).
- |N_ij| ≤ 2^(2b) in each part. *Caller:* by the inequality of Cauchy and Schwarz from Σ_k |r_ik|² ≤ 4^b for all rows. For `elimination/factor.py:1064` this *test* (968-969) has passed before the call. For 814 and 943 it comes later (847-848, 968-969); if it fails there, the front is given up and nothing of it is used. So for these two calls the conclusion holds under the condition that the later test passes. That the sums tested contain all rows used at 814, 943 and 1064 is concluded in `elimination/factor.md`: `PackedFront.conclude`, conclusion 2 (also `PackedFront.pivot_tiles`, 1, and `PackedFront.rows_of_x`, 3).
- The words of the addend C = `H` + `L` are at most 2¹⁰⁰⁰ in modulus. *Caller:* C is a sum of numbers below 2⁷⁰⁰ from `unpack_rows`, shifted on the diagonal by finite losses (796, 1062) or scaled down (925). That the losses are finite after scaling is not tested before the call. The assumption is needed only for "finite" below. If C is not finite, the new numbers are not finite either, **without a report**; this is noticed later, at `elimination/factor.py:1148` or when the pair is packed (`elimination/kernels/factor.cu:130`).

**Concludes.** Outputs: `H` and `L`, overwritten. Let C_hi, C_lo be the old numbers, h, l the new ones, Z_ij = `alpha`·N_ij·2^(−2b), so |Z_ij| ≤ 1. If there is no report (bit 2), then for each part of each entry with j below the limit:
1. h and l are finite, and |l| ≤ u|h|;
2. |h + l − (C_hi + C_lo + Z_ij)| ≤ (6/5)·u²·|h| + 2⁻¹⁵¹·(2.01·|Z_ij| + |C_hi| + |C_lo|).

So if N_ij and the addend are 0 in a part, the result is 0 there; the diagonal of a Hermitian matrix stays real. Entries at or beyond the limit are not touched. A bit is set if the high word of the integer that is found is larger than 2^(2b)(1 + 2⁻⁴⁰) in modulus; an integer that breaks the bound above is not found in every case, which is why the later test is needed.

**Computes.** C + `alpha`·N·2^(−2b), where N is found from its remainders by the Chinese remainder theorem.

**Why.**
- *The call.* Line 380 starts the kernel `reconstruct` (`elimination/kernels/factor.md`) with this object's bytes, M, N, b, `alpha` and the limits. Its assumptions hold: the bytes by `accumulate`; |N_ij| ≤ 2^(2b) by the fourth item under Assumes; 2b ≤ 180 and the shapes by the test; `alpha` = −1; row length N' and channel distance M'N' are multiples of 256; the plan passed its tests (`ModuliPlan.__init__`), so its product is above 2^(180+9).
- *Each entry comes once.* With G groups of 4 (complex: 2) neighbouring columns, thread t takes row ⌊t/G⌋ and group t mod G. A group can contain columns at or beyond the limit. Their bytes may be anything; they only spoil their own digits (`accumulate_digits`), and these are not used.
- *Finite.* The old pair is at most 2¹⁰⁰⁰ in modulus, so conclusion "h' is finite" of the kernel holds. Then its conclusions 1 and 2 are points 2 and 1 here, with Z_ij = `alpha`·N_ij·2^(−b)·2^(−b).
- *An addend that is not finite.* If h were finite, C_hi and C_lo would be finite by the same contract. So h is not finite, and no bit is set for this.
- *Zero.* If N_ij = C_hi = C_lo = 0 in a part, point 2 gives |h+l| ≤ (6/5)u²|h|, and point 1 gives |h+l| ≥ (1−u)|h|. So h = 0, and l = 0.

A part with M = 0 or N = 0 does not come here: the three callers ask m > 0 first, and a tile has at least one column.

**Used by.** `elimination/factor.py:814`, 943, 1064, all on the main stream; the bit is read at 848, 969, 1147. The rounding error is paid by the general term at `elimination/factor.py:1138`: `PackedFront.conclude` in `elimination/factor.md`, conclusion 4. (One subtraction costs there at most 1.21u²·(8d(1+2⁻⁵⁰) + √d) < 11d·u² off the diagonal, by Lemma 1 on that page, and at most 7.3u² on the diagonal, by Lemma 2. Both lemmas start from point 2 here and contain its term with 2⁻¹⁵¹.)

**Open.** Nothing.

## `packed_residues` (lines 386-400)

**Assumes.**
- `src` holds rows of K integers as `pack_rows` stores them. Row i of the result is row `row_map`_i, or row i without a map. *Caller:* `elimination/factor.py:805`, 809, 935, 1049, 1054 pass on what `RowFeed.next` returns (498-503). Before that a kernel on the side stream has compared the check of each row and that the places beyond the limit hold 0 (490-493, bit 16), and the main stream waits for it (502).
- `row_words` and `words` are multiples of 4, and the plan is one for three words. *Test:* `elimination/kernels/factor.cu:513`, by the error code. The first column `k0` is 0 in all calls.
- The kernel reads 16 bytes at once, so the block of memory that holds `src` must begin at a multiple of 16 bytes. *Specification: `Audit/Common/Assumptions.md`, section 8, L14; source of PyTorch 2.9.1 and documents of NVIDIA.* The rows begin at multiples of 16 bytes inside the block.
- The memory is large enough. *Test:* the change of shape at line 395 fails otherwise.
- The memory is not in use by an earlier product. *Caller:* all work on it is on the main stream, in order.
- `conj` is 1 for the second factor of a complex product and 0 otherwise. *Caller:* the five lines above.

**Concludes.** It returns an object with the fields `n_rows` = M, `n_inner` = K, `residue_plan`, `rows_padded` (M up to a multiple of 256), `inner_padded` (K up to a multiple of 128) and `residues`. The other fields of such an object (exponents, norms) are missing; no caller reads them. For i < M:
1. for k < K the bytes lie in −⌊p/2⌋..p−1−⌊p/2⌋ and are congruent mod p to N (kind 0), to N + jN' and N − jN' (kind 1), to N, N', N + N' (kind 2). N + iN' is the stored integer, with −N' in place of N' if `conj` is set;
2. for K ≤ k < `inner_padded` they belong to the integer 0.

Rows from M on are not written; products with them are formed but nobody reads them. There is no rounding and no fault bit.

**Computes.** The remainders of the stored integers modulo all moduli of the plan.

**Why.** The page of `arith/kernels/residue_product.cu` has the one step, `emit_residues`. The change of sign is exact on the words: 2⁹⁶ − (N + 2⁹⁵) = −N + 2⁹⁵, for |N| < 2⁹⁵.

**Used by.** `elimination/factor.py:805`, 809, 935, 1049, 1054; then `negate_columns` for the second factor, and `accumulate`.

**Open.** Nothing.

## `pack_form` (lines 410-422)

*Notation for this section and the next seven.* A stored form S of order n consists of whole numbers N_ij for j ≤ i (two for a complex entry), exponents e_i (`expo`) and losses s_i (`sur`). It stands for the Hermitian matrix with entries 2^(e_i+e_j−92)·N_ij, minus s_i·4^(e_i) on the diagonal. This matrix is also called S, and S[z] = z\*Sz. So the losses are already taken off. S ≤ T means S[z] ≤ T[z] for all z. If a loss is infinite or not a number, S claims nothing. g = n(cx+1)·2⁻⁹² and σ = 1+2⁻³⁰ (`SUM_FACTOR`, `arith/front.py:22`).

**Assumes.** The same as `_pack_form`, with the same suppliers. In addition: no other journal is open in the arena `buffers`. *Caller:* `elimination/block.py:216` tests it before a block; `elimination/factor.py:643` closes its journal; the arenas used at `elimination/block.py:343` and `assembly/final_system.py:568` are new ones (made at `elimination/block.py:318`, `assembly/final_system.py:664`). If a journal were open, only the giving back of memory after a failure would change.

**Concludes.** Outputs: the returned form, `H` and `L` (overwritten), the fault word, room in the arena, the journal of the arena.
1. If the call returns, everything that `_pack_form` concludes holds. The journal is the old one.
2. If `_pack_form` fails with `ArithmeticFault` or because the card has no memory, all room taken in this call is given back, and the exception goes on.
3. After any other failure (a failed test, a full arena) the room stays taken. Nobody in `elimination/` catches it; the piece of work ends as failed (`driver/worker.py:401-409`, 472).

*What of a failed call could still be used:*
- `elimination/numeric.py:339` lies inside the part that catches failures (309-354). Only `ArithmeticFault` is caught (346). Then all bits are cleared (354) and the front starts again. The matrix that was scaled in place is made anew (318). The forms of the parts are untouched, since they are freed only after success (343-344). So nothing of the failed call is used.
- `elimination/numeric.py:296`, `elimination/block.py:343` and `assembly/final_system.py:568` lie outside. There a failure ends the piece of work.

**Computes.** Nothing of its own.

**Why.** The arena writes every array it hands out into the journal (`Arena.take`, 164-168).

**Used by.** `elimination/numeric.py:296`, 339; `elimination/block.py:343`; `assembly/final_system.py:568`.

**Open.** Nothing.

## `_pack_form` (lines 447-524)

Turns a Hermitian matrix, given as a pair of doubles, into a stored form that is not above it. Let A be the Hermitian matrix whose lower triangle is that of `H` + `L`. Let f_i be the given exponents `e` and λ_i the given losses `sur`; both are 0 if not given. F = diag(2^(f_i)).

**Assumes.**
- `H` and `L` are n × n with the same strides, and neighbouring columns are neighbours in memory. *Test: line 457 for the shape of `H`; line 271 for the strides, at the first call of `pack_rows`.* The shape of `L` is not tested. *Caller:* two halves of one tensor at `elimination/numeric.py:296`, 339; made with the shape of `H` at `elimination/block.py:342` and `assembly/final_system.py:568`.
- The numbers `ids` are strictly increasing. *Test: line 457.*
- **The diagonal of `H` and of `L` is real.** No line here or in the kernel tests it. *Caller:*
  - `elimination/numeric.py:296`: the matrix is one leaf, added to 0 by `add_leaf_block`. *Test: `elimination/kernels/factor.cu:359`, bit 4, read at line 523.*
  - `elimination/numeric.py:339` with k > 0: *test* `elimination/factor.py:1191-1193` before the elimination; `eliminate_front_dense`, conclusion 3 (`elimination/factor.md`): the rest keeps a real diagonal. With k = 0 the matrix is a sum of leaves (test as above) and of stored forms: `eliminate_fronts.assemble`, conclusion 3. The diagonal integers of the stored complements are real by conclusion 4 of `eliminate_fronts` (`elimination/numeric.md`), if those of all stored leaves are; for these see conclusion 3 here and conclusion 4 of `form_from_pieces`.
  - `elimination/block.py:343`: a leaf from a file. In block 0 it is a real matrix (`cells/block_zero.py:447`). In the other blocks only leaves of coupled cells are packed (key `"C"`, `count/tree_stage.py:162`, `cells/skeleton.py:183-185`); they come from `congruence_pair`, whose section concludes a real diagonal (`cells/block_zero.py:202-243`). The file holds the lower triangle, and `full_from_lower` (`elimination/block.py:42-73`) keeps it.
  - `assembly/final_system.py:568`: a real matrix (561).
- Nothing is assumed about the size of the entries, or that they are finite. Only the lower triangle counts. The upper one is read at 465-467 (option `clean`), where it can only change exponents and the field `rowmax`. In both calls with this option it is 0: at `elimination/numeric.py:339` by conclusion 3 of `eliminate_front_dense` (k > 0) or of `eliminate_fronts.assemble` (k = 0); at `assembly/final_system.py:568` only places below the diagonal are filled (561-566).
- |l| ≤ 2u|h| for each part of each entry of the lower triangle. Not tested; only conclusion 7 needs it. *Caller:* `elimination/numeric.py:296`: `eliminate_fronts.assemble`, conclusion 3. 339: the same for k = 0, `eliminate_front_dense`, conclusion 3, for k > 0. `elimination/block.py:343`: the file holds copies of the words; for the coupled cells of the blocks l ≥ 1 `congruence_pair`, conclusion 3, for block 0 `RealBlockZero.real_leaf`, conclusion 3 (both on `Audit/cells/block_zero.md`). On the diagonal these two give it only where the high word is finite. That is enough: a word that is not finite is refused in this call (`elimination/kernels/factor.cu:130`, read at line 523), and conclusion 7 is claimed only if the call returns. `assembly/final_system.py:568`: all low words are 0.
- If `sur` is given, `e` is given too, and λ_i ≥ 0 or not a number. *Caller:* only `elimination/numeric.py:341` gives `sur`, only for k = 0, as a sum of products of numbers ≥ 0 (335).
- The exponents are whole numbers of 32 bits, and f_i plus the exponent added here does not wrap. *Caller:* `elimination/numeric.py:209-231`, 326, 333; `assembly/final_system.py:567`; see `Addend.set_units`.
- n(cx+1) < 2⁵³, so that g is exact. *Memory:* the matrix has at least 16n² bytes; n = 2²² would need 2.8·10¹⁴ bytes.
- With several cards: `H`, `L`, `e` are the same on all of them. *Caller:* only `assembly/final_system.py:568` comes here with several cards; each card builds the same small matrix from the same lists (561-567). (At `elimination/numeric.py:296` there is one card, by 174-180. At 339 a front on several cards has k = 0. There line 247 stops the program before: it compares the checksum of the words of one card with that of all words. Only by a coincidence of two 64-bit numbers would it go on.)
- *Global value:* `COLUMN_RULE` (48), read by `column_mask`. It changes only the choice of exponents.
- *Stream:* all kernels here run on the main stream. The reading threads (`elimination/block.py:271-309`) only copy and unfold. The side streams of an earlier large front have ended (`elimination/factor.py:1164`). So no report is lost, and line 523 reads the word after all of them. It also finds a bit that was set earlier, for example by `add_leaf_block`.

**Concludes.** Outputs: the returned form S with all its fields; `H` and `L`, scaled in place if an exponent was changed (no caller reads them again); room in the arena; the fault word, which is 0 on return. If the call returns:
1. **S ≤ F(A − diag(λ))F**, if all losses of S are finite. The fields `ids` and `cx` are those of the input.
2. If `e` is given, 1 holds even with λ_i + 2⁻¹⁰⁷³ in place of λ_i. This is needed at `elimination/numeric.py:335-341`, where the products behind λ can fall below the range of doubles.
3. For each part |N_ij| < 2⁹⁵; the diagonal integers are real. In the lower triangle every high word was finite and at most 4 in modulus after scaling, every low word at most 2.
4. Without a given loss, 0 < s_i ≤ g(1+2⁻²⁹). In general s_i > λ_i·4^(f_i − e_i).
5. e_i ≥ f_i if `e` is given, else e_i ≥ −149. If `clean` is set, `e` is given, and all parts of all entries of `H`, also above the diagonal, are at most 3 (real) or 2.12 (complex) in modulus, then e_i = f_i.
6. `checksum` is the sum modulo 2⁶⁴ over all entries of (row hash)·(column hash)·(hash of the words), over all cards. The columns are cut every 8192 (real) or 4096 (complex) columns; every card holds its own rows.
7. `rowmax`_i is finite and ≥ 0, and it is above 0 at each place i whose row or column in S has a stored whole number other than 0. `PackedFront.run` (`elimination/factor.md`, "the upper limit 600") needs this.

`diag` and `rowmax` are of the size of the diagonal and of the largest entry of a row and column. Nothing more is claimed of them. Both guide exponents (`elimination/numeric.py:207`, 230; `elimination/factor.py:548-552`), and `diag` enters one test of finiteness (`assembly/final_system.py:94`).

**The losses are not tested here.** An infinite loss or "not a number" can be returned; then S claims nothing. It is refused later: by `checked_meta` (606-607) if the form is read or relabelled, by `elimination/factor.py:1148` or 1292 in a front with pivots, by `elimination/kernels/factor.cu:130` in a front without pivots.

*Options.* The four calls are:

| call | `e` | `sur` | `clean` |
|---|---|---|---|
| `elimination/numeric.py:296` | yes | no | no |
| `elimination/numeric.py:339` | yes | if k = 0 | yes |
| `elimination/block.py:343` | no | no | no |
| `assembly/final_system.py:568` | yes | no | yes |

`panel_width` and `host` are never given. If the card is full the arena can still give room on the host; then line 520 copies the words. For n = 0 the maximum of an empty array stops the call (441, or 465-468).

**Computes.** *Exact object:* F(A − diag(λ))F.
1. Exponents d_i ≥ 0 to be added (or any d_i if `e` is not given): a proposal from the diagonal, raised in at most 8 rounds by `_candidate_units`. Any value is right.
2. The lower triangle of `H` and `L` is multiplied by 2^(−d_i−d_j) with `scale_pow2`. This is exact, or it loses at most 2⁻¹⁰⁷⁵ in a word, or there is a report. Only a low word that is "not a number" can pass here without a report; step 5 finds it.
3. λ'_i = RN(RN(RN(λ_i·4^(−d_i))·σ) + 2⁻⁹⁰⁰) if a loss is given and an exponent was changed; else λ'_i = λ_i.
4. s_i = RN(RN(λ'_i + g)·σ).
5. N_ij = y(h_ij·2⁹²) + y(l_ij·2⁹²) by `pack_rows`, with |h_ij·2⁹²| ≤ 2⁹⁴ and |l_ij·2⁹²| ≤ 2⁹³ tested. An entry that is not a number fails the test.

**Why.**
- Each part of N_ij·2⁻⁹² is within 2⁻⁹² of the scaled entry, so the sum of the errors in a row is at most g. For a Hermitian error E, |z\*Ez| ≤ Σ_i |z_i|²·Σ_j |E_ij|.
- `scale_pow2` tests the exponent at the diagonal, so 2d_i ≤ 900 (`arith/kernels/front_kernels.cuh:610`). So 4^(−d_i) is exact, and λ'_i ≥ (λ_i + 2⁻¹⁰⁷³)·4^(−d_i): the factor σ pays the roundings, 2⁻⁹⁰⁰ pays the underflow.
- (1−u)²·σ ≥ 1+2⁻³¹, so s_i ≥ λ'_i + g + 2⁻³¹·g. The last term is at least n(cx+1)·2⁻¹²³. It pays the losses of step 2, at most 2n(cx+1)·2⁻¹⁰⁷⁵ in a row, and the 2⁻¹⁰⁷³ if nothing was scaled.
- *Conclusion 7.* `rowmax`_i is 0 if m_i = 0, else a little more than m_i, the largest |h| in row and column i of the scaled matrix. All these h are finite (conclusion 3, and 0 above the diagonal). A stored number is not 0 only if |h| or |l| is above 2⁻⁹³. In both cases |h| > 2⁻⁹³, by the assumption on the low words (scaling changes it only for much smaller numbers). So m_i > 0. For complex entries the modulus of the library is used; only that it is above 0 matters (`Audit/Common/Assumptions.md`, section 8, L1).

**Used by.** `pack_form` (416), and nobody else.

**Open.** Nothing.

## `Addend.__init__` (lines 536-553)

Exact. An addend is a stored form S that is to be added into a larger matrix, the *front*. For each unknown x of S, `pos`(x) is its place among the unknowns `ids` of the front. For each row of S that this card owns, `loc` is its place in the list `own` of the rows of the front on this card. *Tests: 538 and 542.* If they pass, every unknown of S is in the front, and every own row of S is an own row of the front. **It concludes** also that `pos` and `loc` are strictly increasing; `add_into` needs this. For this the unknowns of the front, those of S, and `own` must be strictly increasing. *Suppliers:* front: `elimination/symbolic.py:122` sorts, and the numbers are different by 48, 80-81, 120 there (for the final system also the test `assembly/index_checks.py:1645`); S: the test at line 457, the sorting at 647 with the test at 642, the sorting at 721 with different numbers as said under `form_from_pieces`, and for the rest of a front the list of the front itself (`elimination/factor.py:977`); `own`: `elimination/factor.py:341-346` and `elimination/numeric.py:245`. The owner depends only on the number of the unknown (117), so test 542 holds whenever S and the front use the same cards. The limit of a row is the number of its stored columns, own row + 1. The checksum starts at 0. The exponents are set by `set_units`. Nothing of S is changed. A failed test ends the piece of work. Used by `elimination/factor.py:681` (own rows of this card) and `elimination/numeric.py:245` (all rows).

## `Addend.set_units` (lines 555-558)

**Assumes.**
- `e` has one whole number of 32 bits for each unknown of the front, and `expo` one for each unknown of S. *Caller:* `elimination/numeric.py:209-231` (through 245), `elimination/factor.py:679` (through 681), 963. For S: lines 488, 685, 800, 982; `elimination/factor.py:1156`.
- The differences do not leave the range of 32 bits. *Caller:* `e` is built from the exponents of the forms and from binary exponents of doubles. One front adds less than 12,000 to the largest modulus of an exponent, also if packing a form raises the exponents in every round (`elimination/factor.py:548-556`, 922, 963, 1196-1244; `elimination/numeric.py:209-231`, 326; `elimination/stored_forms.py:425-500`, 786-798). The tree of a block has cells as its ends, at most 2,548 (fact of the certified run), so fewer than 5,100 calls of `complete` lie one inside the other (`elimination/symbolic.py`). Each makes one front, because every block has one stage (`count/tree_stage.py:185`; for block 0 the array has only ones, `cells/block_zero.py:379`). The last system has at most 2 stages, and its trees are chains with at most 89 leaves (`assembly/final_system.py:428-449, 529-546`; `LIMITS.md`, row 24). Even with 3 fronts for each call exponents stay below 4·10⁸ in modulus and differences below 8·10⁸. (Count by hand, done twice.)

**Concludes.** Outputs: two fields.
1. `col_exp`(x) = `expo`(x) − e(`pos`(x)) for each unknown x of S, and `row_exp` = the same numbers at the own rows. Both exact, in 32 bits.
2. The sums `row_exp`(x) + `col_exp`(y) − 92 stay in 32 bits too. By the count above they stay below 1.6·10⁹ in modulus.

Earlier values are overwritten: what `add_into` adds afterwards is in the new units `e`. What was added before is not changed.

**Computes.** The differences, exactly. **Why.** Definition. That a difference lies in the range that the kernel accepts is not claimed; `add_into` reports it.

**Used by.** Line 553; `elimination/factor.py:966`, after the exponents of the kept rows were raised (963) and before the calls of `add_into` at 1038.

**Open.** Nothing.

## `Addend.add_into` (lines 560-596)

Adds a rectangle of a stored form S to a part of the front. The part has the own rows a ≤ r < b of the front and its columns c₀ ≤ c < c₁. Its entry (r, c) stands at (r−a, c−c₀) in the pair (`H`, `L`). Let E_xy = `row_exp`(x) + `col_exp`(y) − 92.

**Assumes.**
- `pos` and `loc` are strictly increasing and right, and the exponents belong to the units in which `H`, `L` are meant. *`Addend.__init__`, `Addend.set_units`.* The calls at `elimination/factor.py:1038` come after 966.
- `H` and `L` have at least b − a rows and c₁ − c₀ columns, the same layout, and neighbouring columns are neighbours in memory. *Caller:* `elimination/numeric.py:235`; `elimination/factor.py:596`, 1025-1026.
- Each old entry (h₀, l₀) has |h₀| ≤ 2⁹⁰⁰ and |l₀| ≤ u|h₀| in each part. *Caller:* the pair starts as 0 (`elimination/numeric.py:235`, `elimination/factor.py:597`, 1035). Each call of `add_leaf_block` adds numbers below 10²⁰⁰, each call here numbers of at most 2⁶⁹⁵, and both keep the second bound.
- S and the front are both real or both complex. **Not tested.** *Caller:* `elimination/numeric.py:296` and 339 pack matrices of the type of the front; 172 and 176 hand on its `cx`; the roots of the complex stage are complex (`cells/block_leaves.py:601`), and the credits there too (`assembly/final_system.py:202-205`); the leaves of the real stage are real (`assembly/final_system.py:186`, 561, 573); a leaf that was packed at `elimination/block.py:343` is real in block 0 (`cells/block_zero.py:447`, `cells/block_leaves.py:584`) and complex in the others, since `cells/block_zero.py:207` fails for a real matrix. The test of the type at `elimination/numeric.py:183` is skipped for such leaves.
- `amax` begins at the row a, `h1` at own row 0, `h2` at column 0 of the front; `amax` holds bit patterns of doubles ≥ 0. *Caller:* `elimination/numeric.py:236-238`, 246; `elimination/factor.py:599`, 682-683, 687, 1011, 1038.
- `stage` holds at least one row if a panel lies on the host: 3(cx+1)·(width of a panel) ≤ 24,576 words. *Caller:* 2²⁶ words (`elimination/factor.py:689`); 2²⁴ words if a form is on the host (`elimination/numeric.py:239-240`).
- The panels are in memory, not on disk, and no word changed since the checksum was made. *Caller:* `elimination/numeric.py:252-260` reads back what was on disk; only forms still in the list `done` are written out (148-154, 158-165), and those of this front have been taken from it. *Unchanged words:* standing assumption about the machine. The sum compared at `elimination/numeric.py:247` and `elimination/factor.py:1145` is evidence, not certainty, if several words change.
- **The report is read, and no bit is erased before.** *Caller:* at `elimination/numeric.py:246` everything runs on the main stream; the word is read at `elimination/factor.py:1291` or line 523. At `elimination/factor.py:1038` it runs on a side stream; the main stream waits (1060, 1102), and the word is read at 1147. At `elimination/factor.py:599` it runs on a side stream too; the main stream waits for each load (608), and the word is read after the last one (848, 969). In between nothing changes this word in separate steps (`Audit/Common/Assumptions.md`, section 8, N27 (e)).

**Concludes.** Outputs: `H`, `L`, `amax`, the checksum `checksum_acc`, the array `stage` (no meaning afterwards), the fault word, and a returned number of copied bytes that nobody uses. If there is no report (bit 4):
1. For each stored entry (x, y) of S, y ≤ x, with a ≤ `loc`(x) < b and c₀ ≤ `pos`(y) < c₁, exactly once: the entry at (`loc`(x)−a, `pos`(y)−c₀) becomes (h', l') with |h' + l' − (h₀ + l₀ + N_xy·2^(E_xy))| ≤ 3u²(1+4u)·(|h₀| + |RN(N_xy·2^(E_xy))|) in each part, and |l'| ≤ u|h'|. Where the pair was 0 there is no error.
2. All other entries stay as they were. If the diagonal was real and the diagonal integers of S are real, it stays real.
3. `amax` at each row touched is at least its old value and at least the sum over the parts of |h₀| + |RN(N_xy·2^(E_xy))|.
4. `checksum_acc` grows by the sum of the hashes of the words read, modulo 2⁶⁴, with the same weights as when the form was made. So after rectangles that cover all entries once, on all cards, it equals `checksum` if no word changed.

**The losses s_i of S are not taken off here.** The caller does it: `elimination/numeric.py:249`; `elimination/factor.py:773`, 796, 1062, through `pending_surplus` (560-566).

That the rectangles of all calls are disjoint and cover the lower triangle is the duty of the caller: `elimination/numeric.py:246` (one rectangle); `elimination/factor.py:776-782`, 911-912, 981-990.

*Branches.* If no unknown of S lies in the rectangle, nothing happens. Panels on the card and on the host are both covered: on the host as many rows as `stage` can hold are copied first, in order, on the same stream.

*If an exponent is wrong:* if E_xy is outside −700..600, the kernel sets bit 4 and goes on with 2⁰ in place of 2^(E_xy) (`elimination/kernels/factor.cu:202-205`). The matrix is then wrong, and only this bit says so. The checksum is made from the words, not from the exponents, and the vector test (`elimination/factor.py:797`, 1141) starts from the wrong matrix.

**Computes.** *Exact object:* the front in the units e, that is the sum of the forms with entries N_xy·2^(E_xy). Each integer is turned into an exact pair and added with the sum of two pairs (`elimination/kernels/factor.cu:63-79`).

**Why.** `pos` and `loc` are increasing, so the unknowns in the rectangle form one run of columns and one run of own rows, found by a search. In panel p the rows begin with the first own row not above the first column taken; row x has x + 1 − (first column) stored entries there. So each entry with y ≤ x is met once. The rest is the contract of `unpack_rows`.

**Used by.** `elimination/numeric.py:246`; `elimination/factor.py:599` (`_Prefetch._load`), 1038 (`PackedFront.schur_complement`).

**Open.** Nothing.

## `checked_meta` (lines 603-609)

**Assumes.** `d` has the entries `ids`, `expo` and `sur`, the last two as tensors. *Caller:* line 640 with a form from `form_to_dict` (`elimination/block.py:347`) or from a file (`assembly/final_system.py:467`); line 956 with a form from `form_meta` (`elimination/numeric.py:257`, `elimination/block.py:250-251`).

**Concludes.** One output: `d` itself, unchanged. If it is returned: with n = number of `ids`, `expo` and `sur` have exactly n entries, and the losses are doubles, all finite and ≥ 0. *Test: 606-607; "not a number" and ∞ both fail.*

Not tested: the type of `expo`, the order of `ids`, the limits and lengths of the panels, `diag`, `rowmax`, the checksum. Who needs them must name another supplier.

**Computes.** Comparisons only, no rounding. **Why.** Definition.

**Used by.** Lines 640, 956. A failed test ends the piece of work at both: they are reached through `elimination/numeric.py:278` and 279, outside the part that catches failures.

**Open.** Nothing.

## `relabel_form` (lines 632-687)

Gives the unknowns of a stored form new numbers, and changes signs. All steps are exact.

**Assumes.**
- `d` is a stored form S of order n ≥ 1 that holds **all** rows, with panels beginning at 0 and ending at n. *Caller `elimination/numeric.py:179`:* the form comes from `form_to_dict` (test 614: one card holds all rows; `elimination/block.py:347`) or from the file of a root (`assembly/final_system.py:467`, written at `elimination/block.py:399-403`). The panels are those of `StoredForm.layout`. That they begin at 0 and end at n is not tested here. For n = 0 the call fails (641).
- All panels but the last have the same width, a multiple of 4 if there is more than one. *Tests: 643 and 650.*
- The losses are finite and ≥ 0. *Test: `checked_meta`.*
- `new` has n different numbers. *Test: 642.*
- `sg` is missing or has n entries ±1, in the order of `d`. *Test 655 for the values. The length is not tested. Caller:* `assembly/final_system.py:468` makes it from the same list as the unknowns of the leaf (431), whose number is tested at 642.
- The words are those that were stored. *Test 682:* the sum of the hashes of the words read equals the stored one. Evidence, not certainty, if several words changed.
- All cards have the same `d`, `new`, `sg`. *Caller:* each card reads the same files.

**Concludes.** Outputs: a new stored form S\*, and room in the arena. `d` is not changed. No bit of the fault word is set. Let r be the place of unknown a after sorting `new`.
1. The unknowns of S\* are the numbers `new` in increasing order.
2. S\*[y] = S[z] for all y, with z_a = sg_a·y_r, or z_a = sg_a·conj(y_r) with `cj`. There is no error.
3. Exponents, losses, `diag`, `rowmax` are the old ones in the new order. So the losses of S\* are finite and ≥ 0. If `rowmax` has the property of conclusion 7 of `_pack_form` for S, it has it for S\* too.
4. The diagonal integers are those of S; they stay real. `checksum` belongs to the new words and new numbers. The panels have the widths 8192 (real) or 4096 (complex), and each card holds its own rows.

`cj` is never set in the certified run: a leaf of a block may have neither `sg` nor `cj` (test `elimination/block.py:351`), and `assembly/final_system.py:468` sets only `sg`. Conclusion 2 covers it all the same.

If the test 682 fails, the exception is not caught: the call at `elimination/numeric.py:179` is reached only from 278, outside the part that catches failures.

**Computes.** With a, b the old places of r ≥ c: N\*_rc = sg_a·sg_b·N_ab, where N_ab = conj(N_ba) for a < b, and all conjugated with `cj`. Whether the form is complex is read from the length of the first panel (646).

**Why.** The change of sign is made on the 96-bit words. It is right for |N| < 2⁹⁵. The rest is S\*[y] = Σ conj(y_r)·N\*_rc·y_c and that this number is real.

**Used by.** `elimination/numeric.py:179`, for packed leaves of a block and for the roots in the complex stage.

**Open.** Nothing.

## `form_from_pieces` (lines 709-860)

Makes a stored form from rectangular pieces of a Hermitian matrix. A piece (top, bottom, left, right) stands for the rows top ≤ i < bottom and columns left ≤ j < right, in the order of `ids`. `get` gives for it a high part h, a low part l or nothing, and possibly losses for its rows and its columns. Let B be the Hermitian matrix whose lower triangle has the entries h + l of the pieces and 0 elsewhere. Let Λ_i be the exact sum of all losses given for row i.

**Assumes.**
- Each piece is a square on the diagonal or lies strictly below it, inside 0..n, and the pieces are disjoint. *Tests: 732-733, 736.* Of a square on the diagonal only the lower triangle counts.
- The numbers `ids` are different. **Not tested here.** *Caller:* `assembly/final_system.py:186`, 573: tests `elimination/symbolic.py:48` and `assembly/index_checks.py:1623`, 1628, called at `assembly/final_system.py:548` before a leaf is loaded. `assembly/final_system.py:204`: the same tests, called at 455, and `assembly/final_map.py:358`.
- The losses are doubles ≥ 0 of the right length. *Test: 748; "not a number" fails, +∞ passes and is refused at 805.*
- Each row with a loss > 0 lies in a square piece on the diagonal. Not tested. *Caller:* `assembly/final_system.py:178` gives losses only with the diagonal pieces; 204 has one square piece; 573 gives none.
- h, l have the shape of the piece and the type given by `cx`. *Test: 758.*
- Nothing is assumed about the size of the entries or that they are finite.
- For each part |l| ≤ 2u|h| or |l| ≤ 2⁻¹⁰⁷⁴. And the square pieces cover the whole diagonal. Not tested; only conclusion 7 needs this. *Caller:* `assembly/final_system.py:186`: the pairs come from `unpack_rows` into a target that is 0 (|l| ≤ u|h|, its conclusion 3) and are multiplied by ±1, ±2 or ±4; each row that is kept lies in a diagonal piece (110-116). 204: no low part, one square. 573: one square; the matrix is diagonal, and `split_below` (`cells/global_leaf.py:30-38, 66-69`) takes the nearest double for h, so |l| ≤ u|h| or |l| ≤ 2⁻¹⁰⁷⁴ (conclusion 2 on `Audit/cells/global_leaf.md` for 2⁻⁹⁶⁰ ≤ |x|; for smaller x half a last digit of h is at most u|h| or is 2⁻¹⁰⁷⁵, and then l is 0 or −2⁻¹⁰⁷⁴).
- `e0`, if given, has one whole number for each unknown in the order of `ids`. Every value is allowed. *Caller:* `assembly/final_system.py:188`.
- `get` is called only for the pieces that this card owns (number of the piece modulo number of cards). *Caller:* `assembly/final_system.py:183` reads the empty pieces itself, by the same rule.
- With several cards the lists are the same on all, and the sums and copies between cards are right. *`Ranks.reduce_sum`; for `broadcast` (837, 844) `Audit/Common/Assumptions.md`, section 8, N5: it copies the numbers without change (documents of NCCL).*
- n(cx+1) < 2⁵³, and fewer than 2⁵⁰ pieces. *Memory,* as for `_pack_form`; the pieces are a list in memory.
- *Global value:* `COLUMN_RULE`, as for `_pack_form`. *Stream:* everything runs on the main stream; the word is read at 854 after all kernels.

**Concludes.** Outputs: the returned form S; room in the arena; the fault word, 0 on return. The arrays from `get` are not changed. If the call returns:
1. The unknowns of S are `ids` in increasing order, and **S ≤ B − diag(Λ)**, where the unknowns are matched by their number.
2. The losses of S are finite and > 0. *Test: 805.*
3. |92 − e_a − e_b| ≤ 900 for each pair (a, b) covered by a piece. *Test: `elimination/kernels/factor.cu:441-445`.* The callers in `assembly/final_system.py` use this.
4. |N_ab| < 2⁹⁵ in each part. The diagonal integers are real. *Test: `elimination/kernels/factor.cu:456`.* Where no piece lies, the integer is 0.
5. `checksum` is the sum of the hashes over all stored entries, as for `_pack_form`. Panels and rows of the cards as there.
6. `get` was called exactly once for each piece, by the card that owns it. `assembly/final_system.py:190` compares a checksum that is collected in these calls.
7. `rowmax` is finite and ≥ 0, and above 0 at each place whose row or column in S has a stored whole number other than 0. This is needed as conclusion 7 of `_pack_form`.

`diag` and `rowmax` only guide exponents; nothing more is claimed of them.

*Options.* Covered: `cx` 0 and 1, `host`, `e0` given or not, one or several cards, low part missing. `owner` is never given. The calls at `elimination/numeric.py:172` and 176 are not reached in the certified run: no part of the program makes a leaf with the entry `"pieces"`, and 176 needs several cards together with a leaf that is a plain matrix; with several cards (`assembly/final_system.py:471`) `load` gives only forms.

A failure is not caught in any of the calls; they come through `elimination/numeric.py:278`, outside 309-354.

**Computes.** *Exact object:* B − diag(Λ). P is the number of pieces, G the number of cards.
1. Λ'_i = RN((rounded sum of the losses)·(1 + (P+G+2)·2⁻⁵¹)).
2. Exponents e_i: a proposal from the diagonal or `e0`, raised in at most 9 rounds.
3. s_i = RN(RN(RN(g + RN(Λ'_i·4^(−e_i))) + 2⁻⁹⁰⁰)·σ).
4. N_ab = y(h·2^t) + y(l·2^t) with t = 92 − e_a − e_b. The conjugate is taken if sorting exchanges row and column. Reported if t is outside −900..900, if |h·2^t| > 2⁹⁴ or |l·2^t| > 2⁹³ or one is not a number, or if a diagonal integer is not real.

**Why.**
- Each loss vector is at most one addition, and the cards add G − 1: at most 2P + G roundings, with the product. (1−u)^(2P+G)·(1 + 4u(P+G+2)) ≥ 1, so Λ'_i ≥ Λ_i.
- By assumption and conclusion 3, −404 ≤ e_i ≤ 496 in each row with a loss, so 4^(−e_i) is exact. (1−u)³·σ ≥ 1+2⁻³¹, so s_i ≥ g + Λ_i·4^(−e_i); an underflow is paid by 2⁻⁹⁰⁰.
- Each part of an integer has an error of at most 1, so a row has at most g in units of 2^(e_a+e_b). Then as for `_pack_form`. A small imaginary part on the diagonal of h + l is rounded to 0; B is meant with the real part there.
- *Conclusion 7.* Let f be the final exponents. By conclusion 3 for the pairs (a, a), −404 ≤ f_a ≤ 496. All h that count are finite (test of conclusion 4; in a square the part above the diagonal is set to 0 before the maximum). Here a round is one that reaches the test 795; round 0 is not one if it sets the exponents at the zeros of the diagonal (792-794). A round only raises exponents, each by less than 2¹⁰, so nothing wraps, and the exponents e of a round satisfy e ≤ f. Let m be the maxima of a round.
  1. *No e_a is below −1023.* Otherwise 2^(−e_a) = +∞ at 778. All 2^(−e_b) are above 0, since e_b ≤ 496. So each product in the row or column a is +∞ or "not a number", and m_a is +∞, "not a number" or 0, whatever the maximum does with "not a number". In all three cases `pow2_exponent` gives 0 (for +∞: `Audit/Common/Assumptions.md`, section 8, L11). So a is not raised, in this round or later, and f_a = e_a < −1023. This contradicts f_a ≥ −404.
  2. *No m_a is +∞ or "not a number".* By 1 all factors are finite and above 0, so "not a number" does not occur. Suppose that the entry (a, b) gives +∞. Then m_a = m_b = +∞, and as in 1 neither a nor b is raised any more, so e_a = f_a and e_b = f_b. But |h|·2^(−f_a−f_b) < 8 by the test of conclusion 4, so |h|·2^(−f_a) < 2⁴⁹⁹, and nothing overflows.
  3. *The rounds end at 795.* A product is exact, unless its first factor |h|·2^(−e_a) lies below 2⁻¹⁰²²; then it is at most 2⁻¹⁰²²·2¹⁰²³ = 2, and it stays so when exponents are raised. Let E_a be `pow2_exponent`(m_a), so a product in row or column a is below 2^E_a or at most 2⁻¹⁵⁰. An ordinary raise (86) adds at least E_a/2 and at least 0. So it makes the product at (a, b), which is below 2^E_a and 2^E_b, at most 1 (or 2, as said). If a data column has m_a > 2, only the data columns are raised, by E_a − 1 (84-85); then their products are at most 2, and the next raise is an ordinary one. So at the latest the third round finds m ≤ 2. Hence m belongs to the exponents f, and `rowmax` is finite.
  4. *Above 0.* A stored number other than 0 at (a, b) needs |h| > 2^(f_a+f_b−94), also if it comes from l. A low word of at most 2⁻¹⁰⁷⁴ gives 0, since t ≤ 900. So |h|·2^(−f_a) > 2⁻⁴⁹⁸ and |h|·2^(−f_a)·2^(−f_b) > 2⁻⁹⁴, and m_a and m_b are above 0.

**Used by.** `assembly/final_system.py:186` (`real_form`), 204 (`credit_leaf`), 573 (the leaf for κ, ζ). In the source also `elimination/numeric.py:172`, 176, see above.

**Open.** Nothing.

## Other functions

This table is for the whole file.

| function | lines | kind | one line |
|---|---|---|---|
| `odd_hash` | 59-68 | glue, supplier | an odd 64-bit number from a whole number and a seed; the weights of the checksum |
| `column_mask` | 71-79 | proposal | which unknowns are data columns, from `COLUMN_RULE`; changes only exponents |
| `raised_exponents` | 82-86 | proposal | adds whole numbers ≥ 0 to exponents; decided by the tests `elimination/kernels/factor.cu:130`, 441-456 and `arith/kernels/front_kernels.cuh:610` |
| `torch_flag` | 89-91 | glue | the second fault word, written from Python only |
| `reset_flags` | 94-97 | glue, supplier | waits for the whole card, then sets both fault words to 0 |
| `round_up` | 100-101 | glue | next multiple of m |
| `Ranks.__init__` | 107-114 | glue | number of cards, number of this card |
| `Ranks.owner_of` | 116-117 | glue, supplier | the card that owns an unknown: blocks of 32 numbers in turn |
| `Ranks.gather_into` | 124-126 | glue | collects equal parts from all cards, without change and in the order of the cards (*specification: PyTorch, `all_gather_into_tensor`, `Audit/Common/Assumptions.md`, section 8, N5; documents of NCCL*) |
| `Arena.__init__` | 150-162 | glue | a budget on the card and one block of host memory (*`pinned_host_buffer`, `Audit/elimination/transport.md`; there also why no copy uses a run that was given back*) |
| `Arena.take`, `Arena._take` | 164-168, 170-188 | glue | room for n words on the card, else on the host; notes it in the journal |
| `Arena.move_to_host` | 190-199 | glue | copies the panels of a form to the host |
| `Arena.release` | 201-216 | glue | gives room back |
| `StoredForm.__init__` | 222-224 | glue | an empty form |
| `StoredForm.layout` | 226-241 | glue, supplier | own rows, limits of the panels, words of a row |
| `StoredForm.free` | 243-247 | glue | gives the panels back |
| `_factor_lib` | 254-259 | glue | compiles `elimination/kernels/factor.cu` once (*contract of `compile_source`, `Audit/arith/build.md`*); a lock lets one thread in at a time |
| `_ld` | 262-264 | glue | distance of two rows, counted in doubles |
| `copy_rect` | 290-293 | part of `Addend.add_into` | copies a rectangle of words from the host to `stage` |
| `ResidueSum.__init__` | 348-356 | glue | padded sizes and the place in memory |
| `_candidate_units` | 425-444 | proposal, part of `_pack_form` | raises exponents until all scaled entries are at most 2, at most 8 rounds; decided by the test `elimination/kernels/factor.cu:130` |
| `form_to_dict` | 612-618 | glue, supplier | copies a form into a dictionary |
| `empty_form_dict` | 621-625 | glue | the form of order 0 |
| `group_numbers` | 694-700 | never called | |
| `_on_card` | 703-706 | glue | copies a matrix to the card, without pending conjugation, without gaps |
| `_io_pool` | 872-876 | glue | six threads and a buffer for files |
| `file_io` | 879-915 | glue, supplier | moves runs of words between an array and a file |
| `file_io.transfer` | 886-892 | part of `file_io` | repeats until all bytes are moved |
| `_inside` | 918-921 | glue | only plain file names |
| `write_form` | 924-944 | glue, supplier | writes the panels of a form one after the other |
| `form_meta` | 947-949 | glue | everything of a form but its words |
| `read_form` | 952-983 | glue, supplier | the opposite of `write_form` with `form_meta` |
| `form_to_dense` | 990-1008 | glue | the matrix of a form without its losses; only for the self-test (`checks/selftest_stage.py:3487`) |

**What callers use of the suppliers in this table.**
- `odd_hash`: the result depends only on the number and the seed, and is odd. So the same unknown has the same weight in a form, in a front and after reading.
- `Ranks.owner_of`: the result depends only on the number and on the number of cards. So each unknown has exactly one owner, the same one in a form and in every front.
- `reset_flags`: when it returns, no kernel is running and both words are 0. Used at `elimination/numeric.py:354`, `elimination/factor.py:638`, `elimination/block.py:219`. A private word (`arith/residue_product.py:242-249`) is not in place at these moments.
- `StoredForm.layout`: `own` is the increasing list of the rows whose unknown belongs to this card. The limits are 0, w, 2w, …, n, or those given. `words` is the width of a panel, rounded up to a multiple of 4. `first_own` is the place of the first own row that is not above the first column of the panel. So the lower triangle of the own rows is covered once.
- `Arena.take`: two arrays that are both in use do not overlap. On the host each gets its own run of the block, and `release` returns exactly this run.
- `form_to_dict`: words, exponents, losses, limits, checksum are equal to those of the form. *Test 614: one card, so all rows are there.* Used at `elimination/block.py:347`, 399.
- `write_form` and `read_form`: with `whole` not set, a card reads back exactly the words it wrote (`elimination/numeric.py:152`, 165, 257). With `whole` set, the file has all rows, and each card takes its own (`elimination/block.py:260` writes with one card, 250 reads). *Tests: 956 (losses) and 963 (length of the file).* The words themselves are not tested at reading, but by their checksum when the form is added (`elimination/numeric.py:247`, `elimination/factor.py:1145`). For files handed from one unit of work to another `count/tree_stage.py:301` also tests a digest.
- `file_io`: each run is moved completely, or there is no result (890). If the array is on the host, it first waits for the whole card (897), so that no copy into the array is still running.
