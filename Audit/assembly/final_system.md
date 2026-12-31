# assembly/final_system.py

Each block l = 0, …, L has already been eliminated down to a matrix on the unknowns that it shares with others, the *root* S_l. This file adds the roots, the credits of the plane z = 0 and a diagonal matrix G for the numbers κ, ζ, and eliminates what is left. It works in two stages. The *complex stage* takes the blocks l ≥ l₁ and the credits and leaves a matrix C, the *complement*, on the *passive* unknowns. The *real stage* takes C, the blocks 0 < l < l₁, block 0, G and the ties between an unknown η and its copy; it leaves nothing.
The result is two whole numbers. n_neg is a number of squares of linear functionals that make the whole quadratic form positive. b is the number of free real unknowns (ζ, η). PASS needs n_neg = b. Both go to `count/assembly.py:151-162`, then to `count/count.py:50-67, 243-244` and `checks/clauses.py:810-823`.
**Second reading** (of `sweep_phase` only). Compared: the Lean definition with :694 and `FinalSystem.count` (:589-596); the assumptions `complex_stage` and `real_stage` of `sweep_phase.contract` with conclusion 1 of those two sections; its conclusion with conclusion 1 of `sweep_phase`. Those two sections were compared with lines 425-587 later, in a reading of their own; nothing in them had to be changed. Conclusion 1 of both is in Lean, from (E): `Audit/Common/FinalStages.lean`.
**Stored form.** S on n unknowns consists of whole numbers N_ij for j ≤ i (two for a complex entry), exponents e_i and losses s_i. It stands for the Hermitian matrix with entries 2^(e_i+e_j−92)·N_ij, minus s_i·4^(e_i) on the diagonal. S[z] = z\*Sz is the value of this matrix, so the losses are already taken off.
**Notation.** A line number without a file belongs to the file named last before it in the same item, else to this file. u = 2⁻⁵³, RN is rounding to nearest, σ = 1+2⁻³⁰. A *key* names an unknown: a plane datum, κ, ζ, η, a copy of η, a multiplier χ. A real variable is a pair (key, part) with part 0 (real) or 1 (imaginary). "No result" means: a test stops the call, nobody catches it, and the run stops.
**Streams.** `assembly/` makes no stream. The kernels started here run in order on the one current stream. Leaves are loaded between two fronts (`elimination/numeric.py:278`). The side streams of a front done in the packed way have ended by then (`elimination/factor.py:1164`); the dense way uses none. So no report of the kernels started here can be lost. That no report is lost inside the packed elimination is shown by reading: `Audit/Common/Assumptions.md`, section 8, N27 (e).

## `real_form` (lines 58-197)

**Assumes.**
- `d` is a stored form S on n unknowns, unchanged since it was written: its columns are cut into panels that cover 0..n without overlap. *Caller: `FinalSystem.real_stage` (:577, :579) hands over what `read_form` read (:633, :634, :681). Tests here: the panels begin at 0 and end at n (:85); each panel has exactly the length of a complex form if there are two real rows per unknown, of a real form if there is one (:122); the hashed sum of all words read equals the stored one (:190).*
- `rows` has k·n entries with k = 1 or 2. Each is empty (a *dead* row) or a triple (key, part, sign) with sign +1 or −1. The factor c is 1, 2 or 4. *Tests :70 and :79. For n = 0 the division at :69 fails: no result.*
- `ids` numbers the rows that are not dead, in their order, and `rank` sends these numbers to different places. *Caller: `real_stage` builds the list at :526-528; test `assembly/index_checks.py:1623, 1628`, called at :548 before any form is loaded.*
- −1022 ≤ 2e_i ≤ 1023. *Test :53, called at :93 for 2e_i and at :102 for −e_i. The second call also excludes that 2e_i has left the range of 32-bit numbers. A pass makes 4^(e_i) an exact normal double.*
- If S is complex, its diagonal entries are real. *Test :150, for high and low words.*
- **Nothing is assumed about the losses s_i** of the unknowns that have a live row (for the others z_i = 0, and s_i is only assumed to be a number). A loss that is negative by more than 2⁻⁹⁰⁰ in the scale used here, or not a number, or infinite, gives no result. *Tests in the function called: `elimination/stored_forms.py:748` (each amount ≥ 0, false for "not a number") and `:805` (finite).*
- Contract of the kernel `unpack_rows` (`elimination/kernels/factor.cu:183-239`): it writes high and low words whose exact sum is 2^(e_i+e_j−92)·N_ij, both finite; if an exponent is outside [−700, 600] it sets a bit in the fault word. Contract of `form_from_pieces` (`elimination/stored_forms.py:709-860`): from pieces that cover the lower triangle once, with amounts v ≥ 0, it makes a stored form that is not above (matrix of the pieces) − diag(v); if an entry or an exponent is out of range it sets a bit. *Test: the word is read at `elimination/stored_forms.py:854` and again here at :196. All this runs on one stream.*
- Global value: `form_from_pieces` reads the list `COLUMN_RULE` (`elimination/stored_forms.py:767`). It changes only the choice of exponents, and every choice within the range is right. *See `_column_mask` in the table at the end.*

**Concludes.** Outputs: the returned form T; the fault word, which is 0 on return; and room taken in the arena, on the host if there are more than 2·10⁵ live rows. `d` is not changed. For given `rows` put m = number of live rows.
1. T is a real stored form on m unknowns. Its unknowns are the places rank[ids], in increasing order.
2. For every real vector v with v = 0 on the dead rows: **T[v on the live rows] ≤ c·S[z]**. Here z_i = s_(2i)·v_(2i) + i·s_(2i+1)·v_(2i+1) for a complex S, and z_i = s_i·v_i for a real S, with the signs s of the rows.
3. The losses of T are finite and > 0, and |92 − e_a − e_b| ≤ 900 for its exponents at every live pair (a, b).

Real and complex S, all three factors, one card and several cards are covered. If no row is live, the maximum over an empty array at `elimination/stored_forms.py:795` stops the call: no result. The certified run uses only (real, c = 1) for block 0 and (complex, c = 2) for everything else. `chunk` is only the number of rows read at a time. A failed test gives no result: the call stands outside the part of `elimination/numeric.py` that catches failures (:309-354).

**Computes.** *Exact object:* the real symmetric matrix of the form v ↦ c·S[z], on the live rows.
- Entries: W_ij = 2^(e_i+e_j−92)·N_ij as a sum of two doubles, exactly. For complex S each entry a+ib becomes the 2×2 block with rows (a, −b) and (b, a). It is multiplied by both signs and by c. All this is exact. Dead rows and columns are left out.
- Losses: v_i = RN(RN(RN(c·RN(s_i·4^(e_i))·σ) + 2⁻⁹⁰⁰)·σ), once for each live row that belongs to i.
- These pieces go to `form_from_pieces` with the first exponents e_i + 1.
- Two more tests are evidence only and nothing here rests on them: the finite diagonal (:94), and the comparison of both sides of conclusion 2 (without losses) for one random vector (:194). The numbers of this comparison come from matrix products of PyTorch's library (`value`, :137-141). Nothing rests on them, so P4 is not needed here.

**Why.** Let z = p+iq and w = r+it. Then Re( z̄(a+ib)w ) = apr − bpt + bqr + aqt, which is the value of the 2×2 block. The diagonal has b = 0, so the real matrix is symmetric. So without losses both sides agree. The loss of S gives c·s_i·4^(e_i)·|z_i|² = Σ c·s_i·4^(e_i)·v² over its one or two rows. We need v_i ≥ c·s_i·4^(e_i). For s_i ≥ 0 only the first product can lose, at most 2⁻¹⁰⁷⁵, and c times this is paid by 2⁻⁹⁰⁰; the factors σ pay the other roundings. For s_i < 0 it holds because v_i ≥ 0 was tested. Then use the contract of `form_from_pieces`.

**Used by.** `FinalSystem.real_stage` at :577 and :579. The self-test calls it too (`checks/selftest_stage.py:2874`); this is no certified call.

**Open.** Nothing.

## `credit_leaf` (lines 200-205)

**Assumes.**
- H is a real symmetric matrix of finite doubles. *Caller: `FinalSystem.complex_stage` at :464, with the matrices of `plane_credits`; test `assembly/final_map.py:361-363`. Only the lower triangle is read.*
- s is a vector of finite doubles ≥ 0, one for each row. *Same caller; test `assembly/final_map.py:364-365`. Tested again at `elimination/stored_forms.py:748, 805`.*
- `ids` are different places. *Caller :464; tests `assembly/final_map.py:358` and `assembly/index_checks.py:1623, 1628`, called at :455.*
- Contract of `form_from_pieces` and the fault word, as in `real_form`. *Test `elimination/stored_forms.py:854`.*

**Concludes.** Outputs: the returned complex stored form K, room in the arena, the fault word (0 on return). For every complex vector y: **K[y] ≤ Σ H_ij·ȳ_i·y_j − Σ s_i·|y_i|²**. The unknowns of K are the given places in increasing order. The losses of K are finite and > 0. There are no branches.

It does not say that H − diag(s) is a true credit. This is the conclusion of the stage `plane_patches`: pages `Audit/plane/patches_stage.md` (`run`, `merge`) and `Audit/assembly/final_map.md` (`plane_credits`).

**Computes.** *Exact object:* the Hermitian form with the real matrix H − diag(s). The lower triangle of H is handed on as one piece with s as its loss. The exponent e_i is chosen from the size of H_ii, then raised if an entry is large. The stored loss is about s_i·4^(−e_i) + 2n·2⁻⁹².

**Why.** One piece covers the lower triangle, and its loss is s. So this is the contract of `form_from_pieces` for this piece.

That s_i·4^(−e_i) is small is not tested here, and nothing false can come from it: too large a loss gives "loss not below the shift" in the elimination (`elimination/factor.py:1148, 1292`), so no result.

**Used by.** `FinalSystem.complex_stage` at :464.

**Open.** Nothing.

## `save_form` (lines 221-244)

Exact; it supplies the complement for the second stage. It writes a stored form S, whose rows lie on several cards, into one file. It assumes that the panels of S are in memory. *Caller: `FinalSystem.complex_stage` at :476, with the form just returned by `eliminate_fronts`.* It assumes that each row belongs to exactly one card (*`elimination/stored_forms.py:116-117, 232`*) and that exponents and losses are equal on all cards, since only card 0 writes them (*`Audit/elimination/numeric.md`, `eliminate_fronts`, conclusion 7: exponents, losses, diagonal, row maxima, hashed sum and places are the same on all cards, and each card holds exactly its own rows. For the losses and the row maxima this rests on the sum and the maximum over the cards having the same bits on every card: `Assumptions.md`, section 8, N5, documents of PyTorch and NCCL*). Each card fills its own rows and leaves 0 elsewhere; the sum of these 32-bit whole numbers over the cards is therefore exact. **It concludes:** the file holds every panel from its first column on, the panel limits, exponents, losses, diagonal, row maxima, the hashed sum and the places of S, all unchanged, and the extra entries given by the caller. The file is written under another name and then renamed, so it is complete or absent. All cards wait until it is written (:244). S is not changed. If there is no form (nothing kept), the call fails: no result. Used by :476. N5, as named above, stands in documents of PyTorch and NCCL ([links](../Common/Sources.md#n5)). With one card nothing is needed. By reading, little depends on it: if the losses differed in the last bits, the file would hold those of card 0, and conclusion 4 of `PackedFront.conclude` (`Audit/elimination/factor.md`) holds on each card with its own sum. The row maxima only steer exponents. **Open.** Nothing.

## `read_form` (lines 286-306)

Exact; it supplies the forms of both stages. It returns a dictionary with the arrays of one file: panel limits, exponents, losses, diagonal, row maxima, hashed sum, places. The panels are read only when they are asked for (`LazyPanels`), and each request gives the stored panel of that number. With a second file it adds the whole numbers and lists of the root that are named at :46-48, with lists turned into tuples. The number `aid_beta`, if written as a hexadecimal text, becomes the exact double. **It concludes:** what it returns is what was written. This assumes that doubles are stored and read back exactly (*standing assumption*) and that the files are those of this run. *For the roots: the caller `count/assembly.py:57` compares the digest of each file. For the complement: `sweep_phase` (:683-687) and its caller.* It tests nothing itself. Used by :633, :634 and :681.

## `_negative` (lines 318-320)

Exact. It returns t_l, the number of negative pivots found in the tree of one block plus the number found inside its leaves. Both are whole numbers ≥ 0 (*test :311, made by `FinalSystem.__init__` for every root*). The second number is always 0 (*test `count/tree_stage.py:312`*). `FinalSystem.count` and the summary of `sweep_phase` use it (:592, :707, :708).

## `FinalSystem.__init__` (lines 334-417)

This function is exact: whole numbers, lists and names. It joins the numbering of all blocks, so it is written like a contract.

**Assumes.**
- For each l the root S_l is the stored form that the elimination of block l left. *Caller: `final_system` at :637, with the files of `count/assembly.py:127`, written by `count/tree_stage.py:322`.* The part of this that says "made from the matrices of block l" can be false for l ≥ 100, see Why; this data has only the blocks 0 to 78, and in general it is *taken for granted ([glue]: `Audit/Common/Assumptions.md`, section 8, N27)*. For l ≤ 99 it is the conclusion of `run` in `count/tree_stage.py`, with the **[warning]** of that page.
- S_0 is real, and S_l is complex for l ≥ 1. *Supplier: `Audit/elimination/block.md`, `eliminate_block`, conclusion 2, with the mark that `count/tree_stage.py:194` hands over. For l < l₁ the length of the panels tests it again (:122). For l ≥ l₁ no line tests it.*
- Row j of S_l belongs to entry j of its list `kept`. *Supplier: `Audit/elimination/symbolic.md`, `symbolic_fronts`, conclusion 1: the kept unknowns get the last places, in the order of the list. The test `assembly/index_checks.py:1671-1673` compares this for every tree. Here only the lengths are compared (:367, :386).*
- The group limits are [0, l₀+1], the last block is L, all as given in the settings. *Caller `count/assembly.py:26, 126`: [0, 1], so block 0 is the only real one. Tests :338 and :343.*
- The contracts of `Identification`, `check_identification`, `last_front_table` and `plane_credits` (`assembly/final_map.py`).

**Concludes.** It returns nothing. It sets these fields of the object; if a test fails there is no object.
1. `real_roots`, `block_roots`: exactly one root for each block 0..L (:343). Each has whole numbers ≥ 0 as counts, one exponent and one loss for each row, and all losses finite and > 0 (:311-314; "not a number" fails). Each names its own block, and all have the same degree q (:365, :386).
2. Let the group limits be [0, 1], as in every certified call. The list `kept` of block 0 is: both real parts of each plane datum (n, …) with n > 0, whose partner would lie in block n (whether that block has it is not asked here), then the named columns in increasing order (:379-381). The list of a block l ≥ 1 is: its plane data in the order of their list, then all its columns in order (:386-390). This is the order in which `Identification` makes its rows. So row j of S_l belongs to row j there (rows 2j and 2j+1 if two real rows are made for a complex one).
3. `ident`: l₁, the signed lists of keys for l ≥ l₁, and the lists of real rows for 0 < l < l₁ and for block 0. `n_map`: the number of real plane variables that `check_identification` confirmed, or nothing if this check was switched off.
4. `table`: the whole-number table of all rows, factors (1 for block 0, 2 for all others), ties and credited data. It is what the index check reads.
5. `credits`, `patches`: the credits by block. Each credited key belongs to a block l ≥ l₁, is not passive, and stands there with sign +1 (:405-411).
6. `passive_keys`: the passive keys in a fixed order. Here and in both stages a key is called *passive* if the table `X` of `Identification` has two real rows for it. (`X` has only the keys of the blocks l ≥ l₁. So these are the keys of those blocks whose value also occurs in a real row, and besides them each κ, ζ or real port that occurs in blocks l ≥ l₁ only. A key that occurs in real rows only is not in the list.) `L`, `bounds`, `q`, `groups`, `plane`, `glob`: the inputs, renamed.

*Options.* Without G, without credits or without the check of the identification an object is made all the same. Then the outcome is not PASS (G, check), or `count/count.py:217` compares the number of credits with the number of tested patches.

**Computes.** Comparisons of whole numbers and of lists. The program decides nothing here with a rounded number, except that losses are finite and > 0.

**Why.** A failed test or a missing entry raises an error, and then there is no object. So every test below was passed. The limits are [0, 1], so l₀ = 0.

*1.* By :343 the two tables of roots have exactly the names 0 and 1, …, L; a table has each name once. Each root goes through `_root_ok` (:341-342). There the three counts are ≥ 0; every loss is finite and > 0 (`isfinite` is false for "not a number" and ±∞); and exponents and losses are lists of the length of `ids`, the list of the rows. A root without rows passes. By :367 and :386 `kept` has the same length. The degree q is that of S_0 (:348), and :365 and :386 compare the others with it. A block l ≥ 1 names itself (:386). For S_0 the entry `lc` must be 0 (:365). Only the record of block 0 has such an entry (`cells/block_leaves.py:580, 599`), and without it the line stops.

*2, block 0.* The loops :371-375 run over l = 0 only. A line (g, n, …) of the plane list is taken if two things hold: `representative`(n, 0) has the third value 1, that is n ≥ 0; and `representative`(−n, −n) does not lie in block 0. For n > 0 the second mode is (n, n), in block n ≥ 1: the line is taken. For n = 0 it is (0, 0), in block 0: not taken. A line that is taken gives 2g and 2g+1, the two real parts of datum g. After these numbers come those of the named columns, sorted (:376). By :379 this list equals `kept`, in length and in every entry.

*2, block l ≥ 1.* By :388 `kept` equals the list of the numbers g of all lines of the plane list, followed by N, N+1, …, one for each column; N is the number `n_ids`. By :387 all g are below N. N+i is the column i of the list (`Audit/cells/columns.md`, `add_columns`, conclusion 1).

*2, the order.* `Identification` makes the rows of block 0 from `kept`, entry by entry (contract of `_real_rows`), and those of a block l ≥ 1 from the plane list and then the list of columns, in their order (its conclusion 2). It receives the same lists that were compared here (:392-399). (Equal plane lists are kept only once, :352-354. The name under which a list is kept is its bytes, for 64-bit whole numbers in five columns. So lists with the same name are equal.)

*3.* This is the contract of `Identification`. Of its assumptions, number 4 is conclusion 2 for block 0 with the data checks named there; 2, 3 and 7 are tested by it; 1, 5 and 6 are data checks. `check_identification` gets the object just made with the same lists and limits, and the real group is block 0 alone. So its conclusion 3 holds for `n_map`.

*4.* The rows follow the order of `kept`, by conclusion 2. This is what `last_front_table` assumes. Its factors are 1 for block 0 and 2 for the others. The array `pt` is added at :414: one line for each credited key, with the number of the credit in the order of :413 and the five whole numbers n, l, slot, a, b of the key.

*5.* `plane_credits` gives a table by blocks l ≤ L. Test :406 first asks l ≥ l₁, so the list `C[l]` exists. Then for each credited key it asks that `X` has no rows for it, so the key is not passive, and that the pair (key, 1) stands in `C[l]`. By conclusion 1 of `Identification` this says: the unknown is +1 times the value of the key. A key that `X` does not have at all raises an error.

*6.* :417 takes the keys with rows in the order of `X`. This order is the same in all processes (conclusion 5 of `Identification`).

*Options.* Without G the list of its keys is empty and the mark of G is false; without the check `n_map` is nothing. In both cases `outcome` does not give PASS (:614-615). Without credits the table is empty and conclusion 5 says nothing. ∎

*The root of block l is made from the matrices of block l.* If the tree of a block is computed in parts, the name of a part is read with two digits only (`count/tree_stage.py:208-209, 245`). So a part of block 100 is computed as a part of block 10 and stored under the name of block 100. If block 10 has fewer parts, the run stops; if its unknowns or fronts are others in number, a test stops it too. If both blocks have the same structure, no test sees it; the test :386 sees the number 100 and passes. Example: unknowns x₁, x₂, w, part j on x_j and w; in block 10 both parts are [[1, ½], [½, 1]], in block 100 the first part is [[−1, ½], [½, 1]]. Each part has 1498 more unknowns of its own, with the identity matrix. They are needed: a part with fewer than 1500 unknowns forms no front (`elimination/symbolic.py:72`), and the last steps read the right leaves. Block 100 has one negative direction, the program would count 0. Relies on it: `sweep_phase`. Can the certified run reach it? No, on this data: the blocks are 0 to 78 (`LIMITS.md`, section 0; `Audit/Common/Assumptions.md`, section 8, N27). In general it needs L ≥ 100 and a block from 100 on that is cut into parts. L is a number in the data (`data/read.py:1143`), and no line was found that limits it. The cause is that `part_run` reads two digits (page of `count/tree_stage.py`, Why).

**Used by.** `final_system` at :637, and through it `sweep_phase` at :657 and :662. The field `table` is used by `count/assembly.py:130, 141`.

**Open.** Nothing.

## `FinalSystem.complex_stage` (lines 425-481)

**Assumes.**
- The object is as `FinalSystem.__init__` concludes. *Caller: `sweep_phase` at :675, only if there is a block l ≥ l₁ (:674).*
- **Contract of `eliminate_fronts`** (`elimination/numeric.py:103-378`), called at :471, in this form (E). Let F_i be the matrix that leaf i stands for, x a vector on all places, S the form that is left. Then
 Σ_i F_i[x] + Σ_(j ≤ n) |c_j(x)|² ≥ Σ_f Σ_(p pivot of f) g_p·|x_p|² + S[x kept],
 with n the returned number of negative pivots, linear functionals c_j and numbers **g_p > 0**. A front without pivots gives no term. Row j of S belongs to the j-th kept place, and the losses of S are finite and > 0. The shift of a front can be larger than `delta`, about 10⁴ times at most.
- What `eliminate_fronts` asks of its inputs:
 - Fronts and order are right: every leaf enters once, every unknown that is not kept is a pivot exactly once, no unknown is a pivot before all its leaves are in. *Test :455, `check_elimination_order`, on the same lists that are then used.*
 - 0 < delta ≤ 10⁻⁹. *Test `elimination/numeric.py:108`; "not a number" fails.*
 - The leaves are complex stored forms on the right places. *The inner function `load` supplies them, see Computes. That the roots are complex: `FinalSystem.__init__`; no test here.*
 - A front has at most 2²⁰ parts. *No line tests it; on this data it is so, see below.* A pass has at most 65,536 rows. *Taken for granted ([glue]: `Audit/Common/Assumptions.md`, section 8, N27 (f)).* No report is lost. *By reading: item (e) there.*
 - The order of a front needs no limit for (E). (After the run `checks/side_conditions.py:469-494, 656` forms the same fronts again, with other numbers for the unknowns, and demands order ≤ 152642.)
- A credited datum lies in one block only. *Test :434.*
- Global value: `COLUMN_RULE` is set here (:458) for this elimination. It only steers exponents.

**Concludes.** Outputs: a returned triple; the file at `complement_path`; the global list `COLUMN_RULE`; files that the elimination may put into `overflow_dir`; the fault word (0 on return). The card form S is released. The arena is used up to that.
1. Let y be any complex vector with one entry for each key of the stage, y_P its passive part. Let R_l y be the vector (sign_i·y at key_i) over the rows of block l. Then
 **Σ_(l ≥ l₁) S_l[R_l y] + Σ_t (H_t − diag s_t)[y on credit t] + Σ_(j ≤ t_c) |c_j(y)|² ≥ C[y_P] + p(y)**,
 where t_c is the first returned number, the c_j are complex linear functionals, p(y) ≥ 0, and p(y) > 0 if y ≠ 0 at some key that is not passive.
2. The file holds the stored form C exactly. Its row j belongs to the passive key number j. It also holds t_c, the largest loss (as in `real_stage`, conclusion 2), l₁, the shift `delta`, the passive keys and the rows of all blocks as text.
3. The third returned number is the number of keys of kind ζ or η that are not passive. *Test :456.* The caller does not use the returned triple; it reads the file.

If no key is passive, nothing is left and :476 fails: no result. One or several cards: covered as far as the contract of `eliminate_fronts` covers them.

**Computes.** *Exact object:* the sum of the forms of the blocks l ≥ l₁, with signs, and of the credits; then its elimination on all keys that are not passive. The rounding is inside the functions called. `load` gives for a block the root S_l with the signs of its rows. The elimination turns this into a stored form by `relabel_form` (`elimination/numeric.py:179`), which moves words and changes signs without rounding and keeps exponents and losses. For a credit `load` gives the form of `credit_leaf`.

**Why.** Use (E). The leaf of block l has the value S_l[R_l y]. The leaf of credit t is not above (H_t − diag s_t)[y]. By :455 every key that is not passive is a pivot of exactly one front. By (E) its term is a positive multiple of |y_p|². (`_fronts_ok`, :474, tests once more that the largest loss of the front is below its shift.) What is left is C on the passive keys, in their order.

**Lean.** `assembly.final_stages.complex_stage` (`Audit/Common/FinalStages.lean`): conclusion 1 from (E). Assumed: (E) and g_p > 0 for the fronts (conclusion of `elimination.gap_mixed.contract`), that each leaf is not above its block or credit (`load`), and that every key that is not passive is a pivot of a front (:455, :456). It gives the functionals and p in the form that `sweep_phase.contract` asks for; their number is the sum of the counts of the fronts. Files, tests and `load` are not in Lean.

**Used by.** `sweep_phase` at :675. The file is read at :681 and by `checks/side_conditions.py:482`.

**Open.**
- **[warning]** *At most 2²⁰ parts in one front.* `eliminate_fronts` needs it, no line tests it. A front has at most as many parts as there are leaves (`Audit/elimination/numeric.md`, `eliminate_fronts`, Open), and there are at most (number of blocks) + (number of credits) leaves. No line limits either number. Relies on it: `sweep_phase`. Certified run: cannot reach it on this data. There are 79 blocks and 10 credits (`LIMITS.md`, section 0), so at most 89 leaves. What is left is a missing test for other data (`LIMITS.md`, row 24).

## `FinalSystem.real_stage` (lines 483-587)

**Assumes.**
- The object is as `FinalSystem.__init__` concludes. *Caller: `sweep_phase` at :692.*
- If there are blocks l ≥ l₁, `complement` is the stored form C of `complex_stage` for the same object, and row j belongs to passive key j. *Caller :680-687. Test here: one row for each passive key (:491). Without this argument the function would silently leave C out; the caller hands it over whenever such blocks exist.*
- G is given by two square matrices H, L of doubles with one row for each of its keys. *Caller: `count/assembly.py:128`. Tests :571 and `elimination/stored_forms.py:758`; an entry that is not finite sets the fault word (`elimination/kernels/factor.cu:456`). Only the lower triangles are read.* That H + L is diagonal and small enough is not needed here; `count/count.py:172-184` tests it later on the same file.
- Leaves of block 0 may carry a term β·Σ c_i·|x_i|² on their columns. It must vanish. *Test :506: some c_i ≠ 0 and β ≠ 0 (also "not a number") gives no result. If β is missing, the last returned value is false and the outcome is not PASS (:614).*
- (E) of `eliminate_fronts`, as in `complex_stage`, now with real vectors, for the call at :581. What it asks: fronts and order, *test :548*; shift, *test `elimination/numeric.py:108`*; real leaves on the right places, *`load`, see Computes*; number of parts: *not tested, on this data small enough, see below*; rows of a pass: *taken for granted ([glue]: `Audit/Common/Assumptions.md`, section 8, N27 (f))*; no lost report: *by reading, item (e) there*. (The order needs no limit for (E). `checks/clauses.py:823` demands after the run that the returned largest order is at most 152642.)
- Global value: `COLUMN_RULE` is set here (:551). It only steers exponents.

**Concludes.** Outputs: six returned values; `COLUMN_RULE`; files in `overflow_dir`; the fault word (0 on return). Nothing is left on the card (*test :584*). `complement` and the object are not changed.
1. Let x be any real vector with one entry for each real variable. The rows of `Identification` turn x into a vector P(x) for C, A_l(x) for S_l with 0 < l < l₁, and A_0(x) for S_0: two rows (key, part, sign) make one complex entry, a dead row stands for a part that is 0, and block 0 has one real row for each entry. Then for **every x ≠ 0**
 **2·C[P(x)] + 2·Σ_(0<l<l₁) S_l[A_l(x)] + S_0[A_0(x)] + (H+L)[x on κ, ζ] + T(x) + Σ_(j ≤ t_r) c_j(x)² > 0**,
 where t_r is the first returned value, the c_j are real linear functionals, and T(x) = 2·Σ_j 2^(p_j)·χ_j·(±η_j − η'_j) is the sum of the ties, with whole numbers p_j.
2. Second value: the largest loss of a front with pivots, or a larger number from a front without pivots. A loss of such a front that is not a number would be dropped by the maximum (`elimination/numeric.py:363`); no conclusion here rests on it. Third: the largest order of a front. Fourth: the number of real variables. Fifth: the number of variables of kind ζ, η (complex or real port) or copy of η; by :549 all of them are pivots here. Sixth: true if no term with unknown β is left.
3. If G was given, every κ and ζ that occurs belongs to it (:538). Each tie joins two variables that also occur in some other form (:540).

*Branches.* No complement: only if no block has l ≥ l₁. No G: allowed, then the outcome is not PASS. Ties: covered, but a certified run has none (`checks/clauses.py:811-813` demands 0 copies). One or several cards: as far as `eliminate_fronts` covers them.

**Computes.** *Exact object:* the sum in conclusion 1 without the squares, and its elimination on all variables. `load` gives leaf i:
- C and S_l with 0 < l < l₁: `real_form` with two real rows for each unknown and factor 2 (:579). Block 0: one real row, factor 1 (:577).
- G: H and L as one piece of `form_from_pieces` (:573), not above (H+L)[x].
- Ties, at most 512 in one form: entries +1 and −1 between χ_j and its two variables. The exponent is p_j on the two variables and 0 on χ_j, so the entry in the matrix is ±2^(p_j). `pack_form` (:568) keeps these exponents, since all entries have size at most 3 (`elimination/stored_forms.py:462-469`). Every whole number p_j is right, because χ_j can be rescaled.

**Why.** Use (E) with nothing left. By `real_form` the leaves are not above 2·C[P(x)], 2·S_l[A_l(x)] and S_0[A_0(x)]; the leaves for G and the ties are not above their exact forms. By :548 every variable is a pivot of exactly one front. By (E) its factor g_p is > 0 (:585 tests the losses once more). So the right side of (E) is a sum of positive multiples of all x_p², and it is > 0 for x ≠ 0.
(E) speaks of complex vectors and functionals. For a real x it gives real squares: in a real run the factor is an array of real doubles (`elimination/factor.py:663, 1188`; `cx` is 0 at :581), so the functional of a negative column has real coefficients, and c_j(x) is real.

**Lean.** `assembly.final_stages.real_stage` (`Audit/Common/FinalStages.lean`): conclusion 1 from (E). Assumed: (E) and g_p > 0, real coefficients of the negative columns, the bound of the sum of the leaves by the forms in conclusion 1 (`real_form`, `load`), nothing left (:584), and that every variable is a pivot (:548).

**Used by.** `sweep_phase` at :692. The self-test: `checks/selftest_stage.py:3044, 3125`.

**Open.**
- **[warning]** *At most 2²⁰ parts in one front.* No line tests it. The leaves are C, one for each block l < l₁, G, and one for each 512 ties. Relies on it: `sweep_phase`. Certified run: cannot reach it on this data. There are no ties (`checks/clauses.py:811-813`) and at most 79 blocks (`LIMITS.md`, section 0), so N ≤ 81 leaves: C, G and the roots. The parts of a front are different leaves and earlier fronts (`Audit/elimination/symbolic.md`, `symbolic_fronts`, conclusions 3 and 4). Fronts are made only by the inner function `complete`. It is called once for each leaf, once at each of the N−1 joints of the tree, and twice at the end (`elimination/symbolic.py:96, 109, 117`); without ties all unknowns have one stage, so each call makes at most one front. That gives at most 2N+1 = 163 fronts, and at most 244 parts. What is left is a missing test for other data.

## `FinalSystem.count` (lines 589-596)

Exact, in whole numbers without limit of size. With t_l from `_negative` it returns n_neg = t_0 + 2·Σ_(l ≥ 1) t_l + 2·t_c + t_r. With f_l, the number of free unknowns inside the leaves of block l, it returns b = f_0 + 2·Σ_(l ≥ 1) f_l + 2·f_c + f_r. The factor 2 stands wherever a complex form was eliminated: one |c(y)|² is the sum of two real squares, and one complex unknown is two real ones. The inputs t_c, f_c, t_r, f_r come from the caller `sweep_phase` (:694), the others from the roots (*test ≥ 0 at :311*). That t_l is the number found by the tree of block l is compared again at `count/assembly.py:152-154`. All f_l are 0 (*test `count/tree_stage.py:312`*). The callers use both numbers only in comparisons.

## `_fronts_ok` (lines 599-604)

**Assumes.** The record of `eliminate_fronts` has one row for each front: number, order, number of pivots, number of negative pivots, loss λ (the largest over all rows of the front), shift τ, margin. *Caller: :474 and :585; the row is written at `elimination/numeric.py:365`.* That λ is a true bound of the error is the contract of `eliminate_fronts`, not tested here.

**Concludes.** It returns nothing and changes nothing. If it does not stop:
1. The rows are numbered 0, 1, …, N−1 in this order, N the number of fronts. So each front was done once.
2. λ < τ for each front with at least one pivot. A loss that is infinite or not a number fails this comparison.
3. The numbers of negative pivots add up to the reported total.

It says nothing about the loss of a front without pivots. Such a loss is taken off in the form that this front hands on, and it need not be below the shift. For the pivots the contract of `eliminate_fronts` already gives "loss below the shift"; here it is tested again, for all rows of the front.

**Computes.** Comparisons of whole numbers and of stored doubles. No rounding.

**Why.** Read off from the three comparisons.

**Used by.** `FinalSystem.complex_stage` at :474, `FinalSystem.real_stage` at :585.

**Open.** Nothing.

## `outcome` (lines 607-617)

Exact. It turns two whole numbers and five marks into one word. It gives "PASS" only if n_neg = b, the index check gave its own number b_index and it equals b, the index check belongs to these blocks, G was present, no term with unknown β is left, and the check of the identification was run. n_neg < b or b_index ≠ b gives "REFUSED". n_neg > b gives "FAIL". Everything else gives "INCOMPLETE". Only n_neg ≤ b is needed for the theorem; a smaller n_neg is refused as a sign of an error. The inputs come from the caller `sweep_phase` (:715). `count/assembly.py:158` and `count/count.py:63` demand "PASS"; `count/count.py:59, 64-66` demands its main parts again.

## `sweep_phase` (lines 641-717)

**Assumes.**
- The files of the roots, of G and of the credits are those written in this run. *Caller: `Audit/count/assembly.md`, `_blocks` and `run`, conclusion 1; `checked` compares the digest of each file (`Audit/driver/store.md`, `Store.checked`).*
- The phases run in the order "table", "complex", "real", in one folder, each only if the one before succeeded. So the complement that "real" reads was written by "complex" of this run from the same roots. *Caller: `Audit/count/assembly.md`, `run`, conclusion 2; a failed process raises an error (`driver/ranks.py:98-101`). Tests here: the file has the same l₁, shift, passive keys and rows (:683-687). They would not notice other roots; the order in the caller excludes this.*
- The index check read the table of this very object. *Test :670 compares every entry and every number format with the file written by the phase "table"; the caller hands the same table to the index check (`count/assembly.py:130, 141-143`; `Audit/count/assembly.md`, `run`, conclusion 3).*
- No charge eps is taken off the free columns. *Test :668; the caller gives none, so eps = 0.*
- The shift: 10⁻¹⁹ from `count/assembly.py:23, 129`. *Caller: `Audit/count/assembly.md`, `run`, conclusion 6. Tests `elimination/numeric.py:108`, `count/count.py:55`.* That page tests the largest loss of the real stage only. The one of the complex stage is tested at `count/count.py:52-56` (`Audit/count/count.md`, `check_final_system`, conclusion 5). Nothing here rests on either: the stronger test, loss below the shift of the same front, is :602.
- `index_check` holds the result of the index check of this run. *Caller: `Audit/count/assembly.md`, `run`, conclusions 2 to 4: it was made in this run and passed, before anything is eliminated.*
- All processes build the same object, since it depends only on the files. Only process 0 checks the identification (:662), and only its summary is used (`count/assembly.py:151`).
- The contracts of `FinalSystem.__init__`, `complex_stage`, `real_stage`, `count`, `outcome` with their **[warning]**s.

**Concludes.** Outputs for each phase; any other name of a phase gives no result (:678).
- "table": returns the table of `FinalSystem.__init__` and writes it to `final_table.npz`.
- "complex": returns nothing. If there are blocks l ≥ l₁, it writes the file described at `complex_stage`, else no file.
- "real": process 0 returns the summary, the others nothing. Nothing is written except files of the elimination.

*The summary, if its outcome is "PASS":*
1. Let y run over all real coordinates of the last system: both parts of each key of the complex stage that is not passive, and all real variables of the real stage. Put
 Q(y) = S_0[A_0 y] + 2·Σ_(l ≥ 1) S_l[A_l y] + 2·Σ_t (H_t − diag s_t)[y on credit t] + (H+L)[y on κ, ζ] + T(y).
 **There are 2t_c + t_r real linear functionals c_j with Q(y) + Σ_j c_j(y)² > 0 for every y ≠ 0**, and **t_0 + 2·Σ_(l ≥ 1) t_l + 2·t_c + t_r = n_neg = b = b_index**.
2. The fields that callers read: `n_neg`, `b`, `b_index`; `t_real`, `t_block` (the numbers t_l by block); `sur` and `sur_complex` (largest loss in the real and in the complex stage); `delta` and `eps`; `largest` (largest order in the real stage); `copies` (half the number of ties); `credits` (number of credits added); `map_checked` (number of confirmed variables); `global_leaf` (true if G was present); `index_consistent` (the index check passed for the same L, the same groups and the same shared data as all roots). Each is the number computed in this call or read from the complement.
3. `trees_checked` is always true. It carries no information. The two tests that it stands for are :455 and :548; if one of them fails there is no summary.

With any other outcome nothing is claimed; `count/assembly.py:158` then stops.

**Computes.** Reads the files, runs the two stages, adds whole numbers. There is no rounding in this function itself.

**Why.** Take conclusion 1 of `complex_stage` twice and put y_P = P(x). Each |c_j|² is two real squares, so this costs 2·t_c squares. Add conclusion 1 of `real_stage`. The term 2·C[P(x)] stands on both sides and cancels. If y ≠ 0, either a key that is not passive is ≠ 0, and then p > 0, or x ≠ 0, and then the real stage is > 0; both are ≥ 0 always. The equality of the numbers is `count` and `outcome`.

**The whole form.** Conclusion 1 speaks of what is left after the blocks are eliminated. Here is what n_neg says of the form before any elimination.
*Notation.* For block l let z_l be the unknowns that its tree eliminates and M_l the sum of its leaves, a form in (z_l, y_l), where y_l = A_l y are its kept unknowns. z_0 is real, z_l is complex for l ≥ 1. Put v = (z_0, …, z_L, y) and
 W(v) = M_0[z_0, A_0 y] + 2·Σ_(l ≥ 1) M_l[z_l, A_l y] + 2·Σ_t (H_t − diag s_t)[y on credit t] + (H+L)[y on κ, ζ] + T(y).
*Statement.* If the outcome is "PASS", then
 (a) there are n_neg real linear functionals E_j of v with **W(v) + Σ_j E_j(v)² > 0 for every v ≠ 0**;
 (b) so **a real linear space of vectors v on which W ≤ 0 has dimension at most n_neg**.
So n_neg is an upper bound for the number of directions in which the whole form is not positive. It is not claimed to be the exact number.
*Proof.* (a) The tree of block l gives (`Audit/count/tree_stage.md`, `run`, conclusion 1)
 M_l[z_l, y_l] + Σ_(j ≤ t_l) |c_(l,j)(z_l, y_l)|² ≥ G_l(z_l) + S_l[y_l], G_l(z_l) = Σ g_p|z_p|², all g_p > 0.
Take this once for l = 0 and twice for l ≥ 1, and add the terms that enter at the last system only. This gives
 W(v) + Σ_(j ≤ t_0) c_(0,j)² + 2·Σ_(l ≥ 1) Σ_j |c_(l,j)|² ≥ G_0(z_0) + 2·Σ_(l ≥ 1) G_l(z_l) + Q(y).
Add the 2t_c + t_r squares of conclusion 1. If y ≠ 0, then Q(y) + Σ c_j(y)² > 0 and all G_l ≥ 0. If y = 0, then Q(y) = 0 and some z_l ≠ 0, so G_l(z_l) > 0. In both cases the right side is > 0. One square 2|c|² of a complex functional is the sum of the two real squares (√2·Re c)² and (√2·Im c)². So the number of squares is t_0 + 2·Σ_(l ≥ 1) t_l + 2·t_c + t_r = n_neg.
(b) Let W ≤ 0 on the space U. The map v ↦ (E_1(v), …, E_n(v)), n = n_neg, is injective on U: if all E_j(v) = 0 and v ≠ 0, then W(v) > 0 by (a). So dim U ≤ n_neg. ∎
*Not said here:* that W is the form of the analysis (that the leaves lie below it). This is on the pages of the leaves and on `Audit/count/count.md`.

**Used by.** `count/assembly.py:130` (table) and `:167` (the two other phases, one process for each card). The self-test: `checks/selftest_stage.py:1946, 2975, 2991, 3142-3144`.

**Lean.** `assembly.final_system.sweep_phase.contract` in `final_system.lean`, one step: the first part of conclusion 1 (the 2t_c + t_r functionals) and the sum n_neg. The definition is the sum of :694 with `FinalSystem.count`. Conclusion 1 of `complex_stage` and of `real_stage` are its assumptions; P(x) is a real linear map. It assumes besides only C[0] = 0, that the terms of the real stage vanish at x = 0, p ≥ 0, and p > 0 if a value at a key that is not passive is not 0. The equality with b and b_index, the other fields of the summary, the files and the tests are not in Lean. `Audit/Common/FinalStages.lean` joins it to the stages: `assembly.final_stages.last_system` takes the conclusions of the theorems on `complex_stage` and `real_stage` in place of its assumptions, and `assembly.final_stages.whole_form` is (a) and (b) of "The whole form", from conclusion 1 and the inequality of each tree.

**Open.** Nothing of its own. Handed on: the **[warning]**s under `FinalSystem.complex_stage` and `FinalSystem.real_stage`.

## Other functions

| function | lines | kind | remark |
|---|---|---|---|
| `pow2` | 51-55 | part of `real_form` | the double 2^e, exact; test −1022 ≤ e ≤ 1023 |
| `real_form.stored` | 118-135 | part of `real_form` | unpacks one rectangle of S, exactly; adds up the hashed words |
| `real_form.value` | 137-141 | part of `real_form` | value of a form at a vector, for the comparison at :194 only |
| `real_form.piece` | 143-179 | part of `real_form` | signs, factor and 2×2 blocks for one rectangle |
| `_same_table` | 208-218 | part of `sweep_phase` | true only if both tables have the same names, number formats and entries; "not a number" gives false |
| `_tuples` | 247-251 | glue | lists to tuples |
| `LazyPanels.__init__`, `.__len__`, `.__getitem__`, `.__iter__` | 264-268, 270-271, 273-280, 282-283 | part of `read_form` | reads panel p from the file when asked, keeps the last one |
| `_root_ok` | 309-315 | part of `FinalSystem.__init__` | counts ≥ 0, losses finite and > 0, one per row |
| `_column_mask` | 323-327 | proposal | marks the places of columns; it changes only exponents. Range tests of the packing decide: `elimination/kernels/factor.cu:442, 456`, read at `elimination/stored_forms.py:854` |
| `FinalSystem.__init__.plane_rows` | 352-354 | part of `FinalSystem.__init__` | one copy of equal lists |
| `FinalSystem.stage_keys` | 419-423 | glue | keys and rows of the complex stage as text; compared at :685-686 |
| `FinalSystem.complex_stage.load` | 460-469 | part of `FinalSystem.complex_stage` | leaf i: root with signs, or credit |
| `FinalSystem.real_stage.load` | 553-579 | part of `FinalSystem.real_stage` | leaf i: C, root, G or ties |
| `read_global_leaf` | 620-623 | glue | keys, H and L of G as stored |
| `read_credits` | 626-629 | glue | number i of each list belongs to credit i |
| `final_system` | 632-638 | glue | reads all files and makes the object |

No line that forms a bound asks for `LazyPanels.__len__`: the calls of `len` on panels (:225; `elimination/stored_forms.py:509, 667, 809, 958`) get the list of a `StoredForm`. Only the self-test reaches it, at `checks/selftest_stage.py:2997`, where Python asks for the length as a hint when it makes a list. `LazyPanels.__iter__` is used at `elimination/stored_forms.py:645`, `LazyPanels.__getitem__` here at :121.
