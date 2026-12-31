# cells/cell_form.py

For one cell K of the mesh and one block l, this file forms a Hermitian matrix of complex balls: energy and potentials of the cell, minus squares that bound tails, the band and the other blocks, plus rows with multipliers. It is meant to lie below the exact form of the cell. It is made at `cells/block_leaves.py:334` (l ≠ 0) and `cells/block_zero.py:402` (l = 0); the result goes to `cells/elimination.py`, which eliminates the interior unknowns.
**Unknowns.** A mode is a pair (n, l). For each *own* mode j (a mode of block l) there is T_j = (y_j, ξ_j, x_j), where y_j is interior. The vector v holds, in this order: all ξ_j, all x_j, the hold columns, the port columns, the multipliers u_i. Holds and ports are extra trial functions with free amplitudes. Below, "the places of (ξ_j, x_j)" are their positions in v.
**State.** F is the matrix for v. F_j has the rows of y_j and the columns of v. H_j is the matrix for y_j. The *value* is 𝓥 = v\*Fv + Σ_j ( 2 Re y_j\*F_j v + y_j\*H_j y_j ). F stands for the Hermitian matrix with its lower triangle; the functions of this part write both triangles, so what is said holds for each of them alone. (Two other places write only the lower one: lines 1503-1508 and `cells/band_closing.py:501-505`. That the elimination reads nothing else belongs to its page.)
**The list t_j** names the groups of columns in which F_j may be nonzero. The elimination reads only these columns and the hold and port columns (`cells/elimination.py:131-134, 342, 355-356, 578-580`). So whoever writes elsewhere into F_j must enter it in t_j.
**Reading the statements.** X° is any exact matrix that the stored balls X enclose, entry by entry. "The value grows by D" means: if F, F_j, H_j enclose matrices with value 𝓥 before the call, they enclose matrices with value 𝓥 + D after it. F° and H_j° stay Hermitian. All matrices are balls; the variant with plain doubles claims nothing. "Encloses" is used as in `Audit/Common/Words.md`, section 2.
**If something fails.** A failed test ends the form. This is caught at `cells/block_leaves.py:304, 339`; the blocks concerned get no result, and the unfinished form is dropped. (The catch at `cells/block_leaves.py:249` is about reading the data, before a form is made; none of the functions below runs there.) A failure on the card sets a bit in the *fault word*. The word is read before a result is recorded (`cells/elimination.py:203, 249`, `cells/block_leaves.py:377, 435`, `cells/block_zero.py:423`), and then the matrices stored for the cell are thrown away too (`cells/block_leaves.py:282-292`). All work of a form runs on one stream; the second stream (`cells/block_leaves.py:277`) only copies. So no report is lost. "Refused" below means one of these two. An error of Python itself is not caught there and ends the run.
**State of the proofs.** The proofs of `_field_tables`, `_prepare_modes`, `_own_and_cross_potentials`, `_cross_port_columns`, `_xk_diagonal`, `tail_terms`, `_hold_columns`, `row_terms`, `assemble` and `cell_form` are by hand (29 December 2026). Two second readers have done them again from the source, one the first five, the other the last five; what is said there to be reading only stays so. These proofs by hand show that the program forms a lower bound of the formula 𝓔_l; for the pair without `frequency_form` this holds if its diagonal is finite, which the next step tests (`cell_form`, conclusion 1). All functions of this list but `_field_tables`, `assemble` and `cell_form` have a contract in `cell_form.lean` too. That of `_prepare_modes` is about lines 389-396 only, for one mode with a new key. The calls into `arith/` and `cells/band_closing.py` stand there for any results with the properties that the pages conclude; one instance is the definitions of `arith/backends.lean` and `BandTerms.lean`, under the assumption on the tables of moduli (a complex factor that is not a pair of fractions, which no caller passes, is left to any result). `closing_factor` is the definition of `band_closing.lean`. `short_product_batch`: `arith.MatrixCalls.batch_plain.contract`. A run without report is shown only for arbitrary results with these properties. What is said to be reading only is not part of these contracts. One thing is taken for granted: matrices of two leaves are compared by 64-bit keys only, and equal keys are taken for equal matrices (`equality_keys_of_matrices`, `row_terms`; `Audit/Common/Assumptions.md`, section 8, N27). That 𝓔_l lies below the exact form is not shown here. It is the theorem of `Audit/Common/CellForm.md`, with a proof by hand and in Lean (`Common.CellForm.leaves_below_form`), relative to its own hypotheses, some of them open. A second reader has also compared the Lean definitions of `need`, `rows_against`, `row_terms`, `_row_terms_part_B`, `tail_terms` and `_hold_columns` with the program (30 December 2026) and found no difference in the steps that they model. Their paragraphs **In Lean** say what is left out and what is joined by hand. A second reader has also compared the Lean definitions of `lg_tables`, `_prepare_modes`, `_own_terms`, `xk_constant` and `_xk_diagonal` with the program (30 December 2026). In what they cover, none differs from the program. The paragraph **In Lean** of each of these five sections says what is covered. A second reader has compared the Lean definitions of `_own_and_cross_potentials` and `_cross_port_columns` with the program (30 December 2026). No step that is in these definitions gives another formula than the program; at lines 615, 616 and 646 another call of `arith/` then stood for the program's. Since then the definition of `_own_and_cross_potentials` calls `add_into` at these three places, as the program does, and its contract also says that a round writes no H_j but H_i, so that the rounds are chained (`cells/CellFormRounds.lean`); these two changes were read by a second reader on 30 December 2026. The definitions of `_hold_columns` and `row_terms` call `add_into` too, where the program does (lines 1089-1103 and 1160-1166); this change was read by a second reader on 30 December 2026. The paragraphs **In Lean** of the two sections say what the theorems cover.
**Parts.** With one block the form is made in one go (part AB). With several blocks the terms that they share are made once in an inner form (part A, without holds and ports) and loaded into the form of each block (part B); see lines 1332-1336, 1479.

## `equality_keys_of_matrices` (lines 78-86)

**Assumes.**
- `info` holds up to two tables: the matrices K₀ by (n, l), and the closing matrices by (n, l, l'). *Caller: `cells/block_leaves.py:338` and `cells/block_zero.py:424`, after `cell_form`. The entries are made at lines 387-388 and `cells/band_closing.py:332, 339`.*
- Each entry that is still a matrix is stored in complex doubles. *Test: line 83; otherwise the call is refused.* The closing matrices are already keys when they come here (`cells/band_closing.py:339`). No entry is empty: part A, which has no `info`, forms no closing matrix (lines 1128, 1134-1136).
- Two different matrices of the same cell and mode have different keys. *Taken for granted: `Audit/Common/Assumptions.md`, section 8, N27.*

**Concludes.** Nothing is returned. The only change: each matrix in the two tables is replaced by its key. The other entries stay.
- Equal matrices, bit by bit, get equal keys.
- The converse is what the readers use. It is taken for granted, not shown. The number of rows and columns is not part of the key.
- If the call is refused, `info` is not read afterwards (`cells/block_leaves.py:339-342`; in block 0 the table is local to the call that ends).

**Computes.** The key of a matrix is `equality_key` (`cells/band_closing.py:14-16`): the first 16 hexadecimal digits, that is 64 bits, of SHA-256 of all entries in row order. For K₀ the caller has turned −0 into +0 (line 388) and has taken the conjugate for a mode with (l, n) < (0, 0), so that a mode and its mirror image have one key.

**Why.** Equal bits give equal text, and the key is a function of the text. The converse cannot be shown by reading: there are more matrices than keys.

**Used by.** `cells/block_leaves.py:338`, with the keys handed on at 353-355. `cells/block_zero.py:424`, handed on at 425. The keys are compared in `assembly/index_checks.py:1102` (K₀ of the modes with ports) and `assembly/index_checks.py:1144` (closing matrices).

**Open.**
- **[glue]** From equal keys the program concludes that two leaves used the same matrix K₀, or the same closing matrix. Two different matrices with the same 64 bits are not excluded. If it happened, the sum of the leaves could fail to be a lower bound of the whole form. No other test was found that would see it. By accident the chance is about 2⁻⁶⁴ for each pair, if the digest behaves like a random function. A comparison of all entries would close it.

## `PaddedPortData.__getitem__` (lines 96-100)

A short contract, because other functions rely on the place of the rows.

**Assumes.**
- The entry is a matrix X with d rows and a height h ≥ d. *Test: line 98.* The heights are set at lines 1382-1384.
- X is stored in complex numbers whose parts have 32 or 64 bits, so that the conversion to 64 bits is exact. *Caller: `cells/columns.py:330, 334-345` makes only such matrices.*

That the entries are finite is not needed and not tested here: a ball whose high word is not finite claims nothing (contract of `BallBackend.data`, `arith/backends.py:215-218`).

**Concludes.** The result is a ball matrix of radius 0 with h rows. Its last d rows are X, exactly where X is finite; the rows above are 0. Nothing is changed.
- For the port vectors w_j, h is the full length of T_j. That the part on y_j is 0 follows only if d ≤ the length of (ξ_j, x_j), and nobody tests this. It is not needed: every place that a certified run reaches uses all h rows (lines 575-578, 608, 614, 644-647, 661, 689, 1159, 1172, and 1201, 1209 through `cells/band_closing.py:541-543`). The places that leave out the rows of y_j (`cells/band_closing.py:165, 243`) need ports on the band, and `checks/mode_rule.py:65` excludes these.
- For the port rows u_i, h is the length of X itself, so nothing is added and nothing is tested. A wrong length is refused where u_i is multiplied (lines 1164, 1175, 1213, 1218): these products are short ones, which test the inner length (`arith/balls.py:1082`), since u_i belongs to at most 91 rows for degree q ≤ 6 (`checks/side_conditions.py:462`). There is one more place, `cells/band_closing.py:251`. Its product is a long one if the inner length is above 100, and then a wrong height would not be noticed. It is reached only with ports on the band, and `checks/mode_rule.py:65` excludes these.

**Computes.** Zero rows on top of X; no rounding.

**Why.** Copying and the change from 32 to 64 bits are exact.

**Used by.** Every access to the port vectors and port rows at the lines above. A question "is there a matrix for i?" does not come here.

**Open.** Nothing.

## `_CellFormPart2.merge_columns` (lines 141-153)

**Assumes.**
- L is a list of pairs (X_t, g_t), where X_t is a ball matrix and g_t lists one place in v for each column of X_t. It stands for the sum Σ_t X_t v[g_t]. *Caller: line 1177.*
- No g_t names a place twice. *Caller: the lists come from `cells/columns.py:316-325`, which removes repetitions. Test: if terms are merged, `arith/balls.py:1169` refuses a repetition.*
- All X_t have the same number of rows, and as many columns as g_t has places. *Test, if terms are merged: `arith/balls.py:1164`. Otherwise the matrices are only passed on.*

**Concludes.** The result is a list L' of the same kind. No field is changed, and the X_t are not changed.
- For all v: Σ over L' of X'° v[g'] = Σ_t X_t° v[g_t].
- If L has at least two terms, the places named by L' are all different, also between terms. `subtract_square` needs this. A list with one term or none is returned as it is.
- The function handles any overlap of the g_t, not only equal lists.

**Computes.** If no place occurs in two terms: L itself. Otherwise one term (X', g'): g' is the sorted union of the g_t, and X' = Σ_t (X_t, with its columns moved to their positions in g'). The sums are rounded; the radii include it (contract of `accumulate`, `arith/balls.py:1156-1181`).

**Why.** Each g_t is part of the union, so the search in the sorted union finds the exact position. Then column c of X'° is the sum of the columns of the X_t° that belong to the place g'[c]. If the size of the union is the sum of the sizes, no place is shared.

**Used by.** `row_terms` (line 1177), in part AB only. Two kinds of ports can share a column there only if it is a global port. `cells/band_closing.py:184` is reached only with ports on the band, so not in a certified run (`checks/mode_rule.py:65`).

**Open.** Nothing.

## `_CellFormPart2.port_column_matrix` (lines 155-162)

No certified run reaches this function: its only caller returns early (`cells/band_closing.py:209-211`) unless there are ports on the band, and `checks/mode_rule.py:65` demands that there are none. The contract is short.

**Assumes.**
- L is a list, not empty, of triples (k_t, X_t, f_t): k_t lists port numbers without repetition, X_t is a ball matrix with one column for each, f_t is an exact real number. *Caller: `cells/band_closing.py:241-259`; `cells/band_closing.py:256` tests that the list is not empty. Test for repetition and sizes: `arith/balls.py:1164, 1169`.*
- Every X_t has `rows` rows. *Test: `arith/balls.py:1164`.*

**Concludes.** The result is a pair (P, c): c lists the places in v of the ports in the union of the k_t, in increasing order, and for all v: P° v[c] = Σ_t f_t X_t° v[k_t], where port k has place n_x − p + k (p ports, n_x = the length of v without multipliers). No field is changed.

**Computes.** P = Σ_t f_t · (X_t with its columns moved to their positions in the union), with rounding included in the radii.

**Why.** As for `merge_columns`.

**Used by.** `cells/band_closing.py:259`.

**Open.** Nothing.

## `_CellFormPart2.add_sym` (lines 164-167)

**Assumes.**
- X is a ball matrix; a and b list as many places of v as X has rows and columns. *Test: `arith/balls.py:1164`.*
- Neither a nor b names a place twice, and all places exist. *Caller: `ix_x`, `ix_rows` come from the sums of sizes at lines 1366-1375; the port columns are different places (`port_matrices`, `cells/columns.py:301-349`, conclusions 2 and 3). Test: `arith/balls.py:1131-1146`, called by `arith/balls.py:1168-1169`. For a list made on the host it stops the call before anything is written. The pieces of port columns made at line 686 carry no summary: for them (lines 687, 689) a fault is only noted in the fault word, after the writing, and refused at `cells/block_leaves.py:377, 435` or `cells/block_zero.py:423`. There the caller is the real supplier.* The two lists may overlap.
- f is an exact **real** number. *Caller: 1 at line 213, 1200, 1217; −1/2 at line 689; a real quotient at `cells/band_closing.py:270`.*

**Concludes.** The only output is F. The value grows by 2f Re( v[a]\* X° v[b] ).

**Computes.** F[a, b] + f·X and F[b, a] + f·X\*, one after the other, with rounding included in the radii. If f = 0 or X is empty, nothing happens.

**Why.** v[a]\*(fX)v[b] + v[b]\*(fX\*)v[a] is a number plus its conjugate, because f is real. The two additions run one after the other on one stream, so a place that lies in both blocks gets both terms.

**Used by.** `add_col` (line 213), `_cross_port_columns` (line 689), `_row_terms_part_B` (lines 1200, 1217). `cells/band_closing.py:270` is not reached in a certified run.

**Open.** Nothing.

## `_CellFormPart2.add_pair` (lines 177-197)

**Assumes.**
- i and j are own modes, so F_i and F_j exist. *Caller: the loop leaves out every i that is not own (lines 540-541), which settles 585, 588, 593 and the first mode at 639. The second mode at 639 is own, because the others leave at 605-617.*
- B is a ball matrix. Its rows belong to T_i = (y_i, ξ_i, x_i), its columns to T_j, in this order. *Caller: at 585, 588, 593 the matrices of `_substitution` in the coordinates of mode i; at 639 a product of tables of mode i and of mode j. Test: a wrong number of rows or columns is refused by `arith/balls.py:1164`.*
- f is an exact real number. *Caller: 1/2 at all four places.*
- The places of (ξ_i, x_i) are different, and so are those of (ξ_j, x_j). *Contract of `CellForm._offsets`, conclusion 4: `ix_x` of an own mode is increasing.*
- `yy` is set only where y_i and y_j have the same length. *Caller: it is set at lines 585 and 593 only, both with j = i.*

B need not be Hermitian, also not for i = j.

**Concludes.** Outputs: F, F_i, F_j, the lists t_i and t_j, and a returned value. Write B_yy for the block of B on y_i and y_j.
- The value grows by 2f Re( T_i\* B° T_j ) − 2f Re( y_i\* B_yy° y_j ). **The part between y_i and y_j is left out.**
- If `yy` is set, a ball matrix is returned that encloses f(B_yy° + B_yy°\*). For i = j, adding it to H_i restores the missing part. If `yy` is not set, nothing is returned, and the part is lost. This is so at line 588 (potentials) and at line 639 (two own modes). There the lower bound is meant to have other terms for the part between y and y (at 588 they are formed at lines 586-587). That these terms are large enough is not concluded here. It is part of the theorem in `Audit/Common/CellForm.md`, steps 4, 5 and 7 of the proof; see the section of `cell_form`, Open.
- t_i contains the group (ξ_j, x_j), and t_j contains the group (ξ_i, x_i).

**Computes.** With B in blocks B_yy, B_yz, B_zy, B_zz, where z = (ξ, x):
- F gets f·B_zz at (z_i, z_j) and f·B_zz\* at (z_j, z_i);
- F_i gets f·B_yz at the places of z_j; F_j gets f·B_zy\* at the places of z_i;
- the returned matrix is f·B_yy + f·B_yy\*. All sums are rounded, with the error in the radii.

**Why.** 2 Re y_i\*(f B_yz)z_j + 2 Re y_j\*(f B_zy\*)z_i = 2f Re( y_i\*B_yz z_j + z_i\*B_zy y_j ), and the two terms in F give 2f Re z_i\*B_zz z_j. For i = j both additions go to the same place, and the same formula holds.

**Used by.** `_own_and_cross_potentials`: line 585 (energy, returned value used), 588 (potentials), 593 (a correction for groups of blocks; the returned value enters H_i with the factor 2: once for the part left out, once as an extra amount), 639 (potentials between two own modes).

**Open.** Nothing.

## `_CellFormPart2.add_row_pair` (lines 199-207)

**Assumes.**
- j is an own mode. *Caller: line 1022 tests it; at line 1127 j = i is own (line 1126).*
- i has rows with multipliers that have places in v, so i is own too. *Caller: at line 1127 as above. At line 1029 i runs through the own modes that see mode j.*
- The rows of B belong to the multipliers u_i, its columns to T_j. *Caller: lines 1023-1030 cut B by the row counts of the modes; at 1127 B is the matrix of the rows of mode i itself. Test: a wrong size is refused by `arith/balls.py:1164`.*

**Concludes.** Outputs: F, F_j, t_j. The value grows by 2 Re( u_i\* B° T_j ), completely, with the part on y_j. The list t_j contains the group u_i.

**Computes.** With B = (B_y, B_z): F gets B_z at (u_i, z_j) and B_z\* at (z_j, u_i); F_j gets B_y\* at the places of u_i. The errors go into the radii.

**Why.** 2 Re y_j\*(B_y\*)u_i = 2 Re u_i\*B_y y_j, and the rest is as for `add_sym`.

**Used by.** `tail_terms` (line 1029), `row_terms` (line 1127).

**Open.** Nothing.

## `_CellFormPart2.add_col` (lines 209-214)

**Assumes.**
- i is an own mode. *Caller: lines 577, 612, 645 stand in the loop over own modes. At line 687, i comes from the work list filled at line 573 in the same loop.*
- The rows of B belong to T_i. *Test: `arith/balls.py:1164`.*
- **`columns` names only hold or port columns.** This matters, because the function does not enter anything in t_i. *Caller: all four pass places made at lines 1406-1408, that is n_x − p + k with a port number k. By `port_matrices` (`cells/columns.py:301-349`, conclusions 2 and 3) the k are different and 0 ≤ k < p.* The test in `arith/balls.py:1131-1146` alone would only show that the places exist and are different.

**Concludes.** Outputs: F and F_i. The value grows by 2 Re( T_i\* B° v[columns] ), completely. The list t_i is unchanged, and it need not change, because the elimination reads all hold and port columns.

**Computes.** With B in the parts B_y (rows of y_i) and B_z: `add_sym` with B_z, and F_i gets B_y at `columns`.

**Why.** As for `add_sym`; the part on y_i is counted twice by the definition of the value.

**Used by.** Lines 577, 612, 645 (own modes against ports of the same and of other modes) and 687 (ports of other blocks, by pieces of columns).

**Open.** Nothing.

## `_CellFormPart2.subtract_square` (lines 216-255)

The input stands for the vector Z = Σ_j Y_j T_j + Σ_k R_k v[c_k], where j runs through the list J, the Y_j are `Y`, the R_k are `rest` and the c_k are `columns`. The function subtracts at least f|Z|² from the value.

**Assumes.**
- The Y_j and R_k are ball matrices with the same number of rows; the columns of Y_j belong to T_j, those of R_k to c_k. *Caller: lines 1178-1180; `cells/band_closing.py:162-192`. Only the total number of columns is tested (`arith/balls.py:1164`); two wrong numbers that cancel would pass, so the caller must supply each one.*
- J names own modes, each once, and the places of (ξ_j, x_j), j ∈ J, and all c_k are different. *Caller: at 1178 J is the list of keys of a table (line 1146) and holds own modes only (line 1155); the c_k come from `merge_columns`. In `cells/band_closing.py:191` different harmonics give different modes, and the c_k are the places of multipliers of different modes. Test for all: `arith/balls.py:1168-1169`. The joined list is made on the host (line 224), so the first `accumulate` stops before anything is written if a place is repeated or does not exist. The strips at line 233 are pieces of this tested list.*
- f is an exact number, f ≥ 0. *Caller: at 1180 f = 1/(1−ε) with 0 ≤ ε < 10⁻⁶ (test `cells/band_closing.py:51`). At `cells/band_closing.py:191` f = 1/(Λα); α = 0 has left the loop at 169-171, and `band_terms` must conclude Λ > 0 and α > 0.*
- If `skip_y` is not set: J is not empty (*test: line 1167*), and H_j exists for j ∈ J (*caller: set at lines 555 or 585 by a step that `assemble` runs earlier, lines 1254 and 1260*).
- If `skip_y` is not set: each c_k lies in the hold or port columns or in a group named in `touched_by`. *Caller: lines 1173 and 1175 pass port columns; `touched_by` is empty there.*

**Concludes.** Outputs: F; and, if `skip_y` is not set, also F_j, H_j and t_j for j ∈ J. Nothing is returned.
- *`skip_y` not set* (line 1178): new value ≤ old value − f|Z°|², for all v and all y. No term between y_j and y_k with j ≠ k arises, so the value keeps its form. To each t_j are added the groups (ξ_k, x_k), k ∈ J, and `touched_by`.
- *`skip_y` set* (`cells/band_closing.py:191`): new value = old value − f|C°v|², where C°v is Z° without the parts Y_j y_j. F_j, H_j, t_j do not change. That the parts on y_j may be left out for band modes is a statement about the exact form: `Audit/Common/CellForm.md`, step 4 (couplings between y-parts and band modes) and step 9 (the square that is left).

**Computes.** Let Y_j = (Y_jy, Y_jz) and C = (Y_jz for j ∈ J, then all R_k), with the matching list of places.
- F gets −f·C\*C at these places. Up to 8192 columns this is one product; above that it is done in strips of 4096 columns. Each entry is added exactly once.
- w_j = the rounded Frobenius norm of the middle of Y_jy, plus 10⁻³⁰⁰; x_j = (w_j / Σ_k w_k)·(1 − 2⁻²⁰), rounded.
- The *shares*, as exact fractions: s_j = ⌊2³⁰ x_j⌋/2³⁰ + 2⁻⁴⁰. Line 245 demands Σ s_j ≤ 1 without rounding.
- F_j gets −f·Y_jy\*C at the places of C. H_j becomes H_j − (f/s_j)·Y_jy\*Y_jy. All rounding errors go into the radii; f/s_j is an exact fraction before it is turned into a ball.

The norms are only a proposal; any shares with s_j > 0 and Σ s_j ≤ 1 are allowed. Always s_j ≥ 2⁻⁴⁰ > 0. If a norm is infinite or not a number, the conversion to a whole number at line 244 raises an error of Python. This error is not one of those caught at `cells/block_leaves.py:36`, so the program stops without a result. If only the sum of the norms overflows, all x_j are 0 and the shares are still allowed.

**Why.** Put a_j = Y_jy y_j. By Cauchy and Schwarz |Σ a_j|² ≤ (Σ s_j)(Σ |a_j|²/s_j) ≤ Σ |a_j|²/s_j. So |Z|² = |Cv + Σ a_j|² ≤ |Cv|² + 2 Re Σ a_j\*Cv + Σ |a_j|²/s_j. The function subtracts f times the right side: the first term by F, the second by the F_j, the third by the H_j. With `skip_y` only the first term is subtracted. The shares are fixed numbers, so this holds for every choice of exact matrices in the balls.

**Used by.** `row_terms` (line 1178), in part AB only. `band_terms` (`cells/band_closing.py:191`), in parts AB and A.

**Open.** Nothing.

## `_CellFormPart2.lg_tables` (lines 263-275)

This contract includes `curl_combine` (lines 257-261), which multiplies a fixed table with a ball matrix.

For a 3×3 matrix G and a vector c put L_G c = [Gc]_× − ½ [c]_× G^T, where [a]_× is the matrix of b ↦ a × b. Let φ_p be the products of a radial and a vertical polynomial, p = (j, l) with 0 ≤ j, l ≤ Q, orthonormal on the cell K with weight r if K touches the axis, and with weight 1 otherwise. n_S = (Q+1)² is their number, and n_V = Q² is the number of those with j, l < Q. For the harmonic a the data give G_a(r, z), each of its 9 entries a polynomial of degree ≤ d in r and in z.

**Assumes.**
- The field table of a has 9(d+1)² coefficients for G. *Test: the change of shape at line 271 fails otherwise. d is read at line 1296 from the field W of the first harmonic; data check `check_modelDegrees`, `checks/data_conditions.py:1768-1784`: all fields of a cell have one degree, and the two degree axes come last.* G_a means here the polynomials with these coefficients, in the order (entry, degree in r, degree in z). That they are the right functions is a matter for the pages of the models.
- `FieldMultiplier.__call__` (`cells/field_products.py:48-61`) encloses the products ∫ r^(1+x) g φ_p φ_q dr dz for each entry g. *Contract of that function, for this cell, d and Q (lines 1298-1303).*
- The list of the n_V low places is set. *Caller: line 284, before both uses.*
- x is 0 or 1. *Caller: 0 at line 295; 1 and 0 at line 1109 (lines 1111-1112).*

**Concludes.** The result is a pair (low, full) of ball matrices. No field is changed. Let
M(s, c; p, q) = ∫_K r^(1+x) ( L_{G_a}(r,z) e_c )_s φ_p φ_q dr dz, where s runs through the 9 entries in row order and c = 1, 2, 3.
- low has 9n_S rows (s, p) and 3n_V columns (c, q), only q with both degrees < Q, and encloses M(s, c; p, q).
- full has 3n_S rows (c, p) and 9n_S columns (s, q), and encloses the same M(s, c; p, q). There is no conjugate in it.

**Computes.** For each s, c: Σ_g A(g, c, s)·(product table of the entry g of G_a), with the fixed table A of 9·3·9 = 243 numbers from `cells/field_products.py:73-85`; its entries are 0, ±½, ±1, exact doubles. Then the entries are only put in another order. Rounding arises in `FieldMultiplier.__call__` and in one matrix product (261), and the radii include it. Its inner length is 9: the fixed table is 27 × 9, the other factor has one row for each entry g. So it takes the short way, which tests the length (`arith/balls.py:1082`).

**Why.** L_G c is linear in G, so L_G e_c = Σ_g G_g · L_{E_g} e_c with the unit matrices E_g, and A(g, c, ·) is L_{E_g} e_c in row order. φ_p φ_q is symmetric in p and q, so `full` needs no second table. The formula of the table is proved in Lean, for every G (`lg_identity`, `Audit/cells/CellFormOwn.lean`).

**Used by.** `_field_tables` (line 295, uses `low`), `_band_tables` (line 1109, uses `full` for x = 1 and x = 0).

**In Lean.** `_CellFormPart2.lg_tables.contract` (`Audit/cells/cell_form.lean`; the table and `lg_identity` in `cells/CellFormOwn.lean`) covers lines 272-274, with `curl_combine`. It assumes that no failure is reported and that the nine outputs of `mult` enclose matrices m_g. It concludes that low and full enclose Σ_g A(g, c, s) m_g, with the rows and columns given above. `lg_tables.encloses_integrals` (`cells/cell_form.lean`) assumes conclusion 1 of `FieldMultiplier.__call__` for the nine entries and concludes that low and full enclose M(s, c; p, q). *Supplier: the contract of `FieldMultiplier.__call__`, which in Lean still assumes its two tables (`cells/field_products.md`).* Not in Lean: reading G from the fields (271), the call of `mult` and the failures that it reports, and the choice of x. The matrix product stands for any result with the property of `mm`.

**Open.** Nothing here. The bound rests on `FieldMultiplier.__call__`, which has its own page.

## `_CellFormPart2._field_tables` (lines 277-315)

**Assumes.**
- As for `lg_tables`, and the same for the field S: 9(d+1)² coefficients, *test at line 289*. S need not be symmetric here.
- What the store of the cell holds under the names used here was made for the same cell, the same degrees and the same field. *Test for box, symmetry number, degrees, kind of arithmetic and list of harmonics: lines 1337-1340. The values of the field are not part of this test. Caller: `cells/block_leaves.py:278` makes a new store for each run over one cell, and lines 231, 301, 335 there pass the one field of this cell.*
- A mode has one number in the list of modes. *Caller: line 1309. If a mode stood twice, the later number would count; that the modes are different is for `CellForm.__init__` to conclude.*

**Concludes.** Nothing is returned. Fields set, for all harmonics a = (a₁, a₂) and with φ_p, n_S, n_V as in `lg_tables`:
- the list of low places: p = (j, l) with j, l < Q, in the numbering j(Q+1) + l;
- `S_mult`[a]: 3n_S rows (c, p) and 3n_S columns (c', q), encloses ∫_K r S_a(r,z)_{cc'} φ_p φ_q dr dz;
- `LG_low`[a]: the matrix `low` of `lg_tables` for x = 0;
- `near_shifts`: the harmonics a for which some own mode (n, l) has (n − a₁, l − a₂) as an own mode; `pos_in_near`: the position of a in this list, counted from 0;
- `S_mult_cat`, `LG_low_cat`: the matrices S_mult[a], and LG_low[a], for a in `near_shifts`, side by side in this order. So block number k of the columns belongs to the harmonic with position k. Lines 598-623 use exactly this. If part A is not made here, or if the list is empty, both are empty. Then no own pair exists or its terms come from the stored part, and lines 598-599 are not reached: they need two own modes and stand after the branch at 564-579;
- `many_pairs`: whether (number of near harmonics)·(number of own modes) > 400. It only decides in which order products are made (lines 527, 628).

The two tables `S_mult` and `LG_low` are copies of the stored lists, so emptying them at `cells/elimination.py:585-587` leaves the store as it is.

**Computes.** S_mult[a] is the output of `FieldMultiplier.__call__` in another order; no further rounding. The rest is choice of indices.

**Why.** In the order of the code.
- *Low places (284).* The place p = (j, l) has the number j(Q+1) + l. The line lists these numbers for j, l < Q, row by row. They are different and below n_S.
- *`S_mult` (286-294).* `FieldMultiplier.__call__` is called with n_in = jr = jz = Q+1 and x = 0. The functions f_i are the nine entries S_a(c, c'), i = 3c + c'. By its conclusion 1 the entry (i, p, q) encloses ∫∫ r S_a(c, c') φ_p φ_q. Line 291 writes i as (c, c') and puts the axes in the order c, p, c', q. So row c·n_S + p and column c'·n_S + q hold this number. `view` moves whole balls and rounds nothing.
- *`LG_low` (295)* is the first output of `lg_tables` for x = 0.
- *Store.* The names of the two tables contain no further data. The exact tables depend on the cell, d, Q, the harmonics and the fields, and these are fixed within a store (second assumption). So `memoized` gives an enclosure of the same exact tables. Lines 294-295 make a new list with the same matrices; emptying the new list does not touch the stored one.
- *Near harmonics (298-307).* For an own mode s and a harmonic a the loop asks whether s − a is in the list of modes and is own. This is the definition. `index_of` gives the right place by the third assumption. The harmonics are the keys of a table, so they are different, and each has one position.
- *Side by side (308-311).* Each S_mult[a] has 3n_S columns and each LG_low[a] has 3n_V. So block k is the columns 3n_S·k, …, 3n_S·(k+1) − 1, and the same with 3n_V. `cat` rounds nothing. The key contains the list of harmonics in order.
- *Lines 598-599.* They are reached only in parts AB and A (579 leaves in part B), and only if some own i and own j with i − j = a exist (597). Then a is near, and both matrices are there. ∎

**Used by.** `assemble` (line 1252). The results are read at lines 331-335, 495-498, 598-599, 621-623, 678-682 and in `cells/band_closing.py:125-145`; the list of low places at 270 and 728, `many_pairs` at 527 and 628.

**Open.** Nothing.

## `_CellFormPart2.K0_for` (lines 317-351)

The matrix K₀ is a **proposal**. The unknown y is replaced by y − K₀z with z = (ξ, x). This is a one-to-one change of variables for every matrix K₀, so no test of its quality is needed. The callers need only the properties below.

**Assumes.**
- `S_mult` and `LG_low` are set. *Caller: line 1252 runs before 1253.*
- The table of matrices already made belongs to this cell, these degrees and this number of extra inner functions (`xi_volume`). *Caller: line 370; either a table for this form only, or the store of the cell. The store is new for each run (`cells/block_leaves.py:278`), and a run has one `xi_volume`: 0 at `cells/block_leaves.py:452`, a positive one at 460 without block 0. Block 0 passes none, which means 0.*

Not assumed: that K₀ is finite, or that it is near the best matrix.

**Concludes.** Outputs: the pair (K₀, key), and possibly a new entry in the table of matrices. K₀ has the rows of y and the columns of z, in complex doubles.
- (a) *One exact matrix.* The caller uses K₀ as balls of radius 0 (line 389). They enclose an exact matrix K°: the finite entries of K₀ as they are, and one fixed number in place of each entry that is infinite or not a number. The number 0 is always allowed.
- (b) *Mirror image.* For equal numbers of the mode, the matrix for −n is the conjugate of the matrix for n, entry by entry. The numbers are equal for n and −n if they come from `CellBlock.k0_numbers` (`cells/leaf_data.py:328-336`; its contract: they depend only on the cell and on |n|). Every mode of a leaf has them, as `k0_base` (`cells/leaf_data.py:369, 380`). For n = 0 the matrix is real.
- (c) *Key.* Within one table, K₀ is determined by the key: n and the six numbers e, e_ω, a_vK, a_ω, a_s, a_v of the mode. So parts A and B of one form, and different blocks with equal numbers, get the same K₀, bit by bit.
- (d) *Corners.* If n = 0 and the cell does not touch the axis, and the four values of the solver in a row are finite, then the entries of this row in the four columns "stream function at a corner" have the exact sum 0. The only known use is the removal of the stream function at a corner from the unknowns. A run that passes removes none (test `checks/clauses.py:828-832`, demanded at 947 and 971). So nothing is claimed for rows with values that are not finite.

That two leaves of different blocks use the same K₀ for a mode with ports is **not** concluded here. It is tested by the keys; see `equality_keys_of_matrices`.

**Computes.** All in plain doubles: a matrix H = energy + potentials − (strain term of the harmonic (0,0), if there is one), from the middles of the tables; then K₀ ≈ (H_yy)⁻¹H_yz by a linear solver, for |n|. For n < 0 the conjugate is returned. For the corner columns with n = 0: let m be the largest modulus of the four values in a row, plus 10⁻²⁰⁰, let 2^(E−1) ≤ m < 2^E (`Audit/Common/Assumptions.md`, section 8, L11), and t = 2^(E−45). The first three values are rounded to whole multiples of t, and the fourth is replaced by minus their sum.

**Why.** (a) If the high word is not finite, the ball claims nothing about the number (`arith/backends.py:215-218`); even in the stricter reading, where +∞ with radius 0 claims x ≥ 0, the number 0 fits. The products that use K₀ keep this: then their radius is not finite, or a fault is reported (contract of `mm`, `arith/backends.py:292-297`). (b), (c) Line 350, and the formula uses nothing else that can differ within one table. (d) The multiples are at most 2⁴⁵ in modulus, so the sum of three is exact. If a multiple or the sum overflows, the stored value is infinite, and K° has there the exact number, which has the same sign.

**Used by.** `_prepare_modes` (line 384). The key also names stored matrices in the shifted coordinates (lines 391-397, 420, 431, 444).

**Open.** Nothing.

## `_CellFormPart2._substitution` (lines 353-365)

**Assumes.**
- K₀ is a ball matrix that encloses an exact matrix K°. *Caller: line 389, radius 0.*
- b is the number of rows of K₀, and it is the length of y. *Caller: line 383. The count comes from the degrees and from whether n = 0 and whether the cell touches the axis; the two variants of the geometry (lines 327 and 377) get the same data.*
- Each X given to the returned functions has the columns (y, z), z = (ξ, x), and for the second one also the rows (y, z). *Caller: lines 392-393, 421-432, 438, 445, all with matrices of the geometry of line 377.*

X need not be Hermitian.

**Concludes.** The result is two functions; no field is changed. With T = (I, −K°; 0, I), that is, T(y, z) = (y − K°z, z):
- the first gives, for X, a ball matrix that encloses X°T;
- the second gives a ball matrix that encloses T\*X°T.

It is the same exact K° in all calls and on both sides. So all matrices of one mode are written in the same new coordinates. This holds although each call may round differently, because K° is one matrix and not a matrix chosen from balls again.

**Computes.** With X = (X_y, X_z): the first function gives (X_y, X_z − X_y K₀), with the rounding of one product and one difference in the radius of the second part. The second function applies the first one, takes the adjoint, applies the first one again and takes the adjoint.

**Why.** (X_y, X_z)T = (X_y, X_z − X_y K°). And ((X T)\*T)\* = T\*X T.

**Used by.** `_prepare_modes` (lines 390-396: strain, velocity, and through them the vorticity), `_own_terms` (lines 421-423, 428-432, 438: energy and potentials; 445: rows with multipliers).

**Open.** Nothing.

## `_CellFormPart2._prepare_modes` (lines 367-407)

*Notation for this section and the next ten.* The unknowns T_j = (y_j, ξ_j, x_j), the state F, F_j, H_j, t_j and "the value grows by D" are those of the introduction. In the program F_j, H_j, t_j are called `Fy`, `Hyy`, `y_touch`. Further:
- K = [r₁, r₂] × [z₁, z₂]. r̂ = r, but r̂ = 1 on a cell at the axis (r₁ = 0). The basis polynomials b_j c_l are orthonormal on K for the weight r/r̂. n_S = (Q+1)², n_V = Q². d is the degree of the fields. P_N is the projection on degrees ≤ N in r and in z, and ‖·‖ is the norm on K for the weight r/r̂, that is the norm of the coefficients.
- A mode has the label (n, l), and k = n·m. "x-part" means (ξ, x). The matrices S (9n_S rows, order: matrix entry, degree in r, degree in z) and V (3n_V rows) give the coefficients of the gradient s and the velocity v of a mode. s is the whole gradient of v (9 entries), not its symmetric part; where this page speaks of the strain of a mode, s is meant. Ω = C S gives the curl ω, where C is a fixed 3×9 matrix with entries 0, ±1.
- For a harmonic a of the fields, L_a is the matrix `LG_low[a]` of ⟨s, r̂ L_{G_a} v⟩ and Σ_a the matrix `S_mult[a]` of ⟨ω, r̂ S_a ω'⟩.
- w_j is the port matrix of the mode j, and η are the port numbers. Outside the own block T_j is replaced by w_j η.
- *The store.* `memoized` (1422-1428) returns the value kept under a key, or makes it. So each function must show that its key determines the matrix. The header test (1337-1340) covers box, m, q, Q, the kind of arithmetic, the list of harmonics and d. It does not cover the coefficients of the fields and the number `xi_volume` (how many unknowns are moved from y to ξ).
- *Failures*, in addition to the introduction. Only finished entries of the store remain after a failed call. If a report was set, the whole store is cleared (`cells/block_leaves.py:282-292`, used at 341, 380, 396); after a failure in block 0 it is always cleared (306). The catch at `cells/block_leaves.py:249` lies around the choice of the numbers only; no form is made there.

**Assumes.**
- `geometry` with ball arithmetic returns enclosures of S, V, the energies and Gram matrices of the mode, for this box, k = n·m, q, Q and `xi_volume`, in the order y, ξ, x, and with the same n_y, n_ξ, n_x as the floating-point geometry of the constructor. *Supplied by the contract of `geometry` (`cells/cell_geometry.py:186-211`); the constructor passes the same arguments (1307).*
- `K0_for` returns a matrix K₀ of size n_y × (n_ξ + n_x) and a key; within one store the key determines K₀. *Contract of `K0_for` (317-351).* K° is the one exact matrix of its conclusion (a). The balls made of K₀ at 389 enclose it, also if an entry of K₀ is not finite. Nothing is assumed about the quality of K₀.
- `_substitution(K₀, n_y)` returns the two maps X ↦ XP and X ↦ P*XP, with P = [[I, −K°], [0, I]]. *Contract of `_substitution` (353-365).*
- One store is used for one set of field coefficients and one value of `xi_volume`. *Supplied by the caller: a new store is made in each run (`cells/block_leaves.py:278`), the fields are those of the cell object (301, 334-335). Block 0 is formed without `xi_volume`, that is 0 (`cells/block_zero.py:402-404`). It occurs only in the first run, which has `xi_volume` 0 (`cells/block_leaves.py:452`); the repeated runs leave block 0 out (456, 460).* `run` gets `xi_volume` as one argument.
- The options read: `xi_volume`, the presence of a store, of `info` and of groups.

**Concludes.** The outputs are:
- the list `geo`: each entry is replaced;
- `OmV`, `energy`, `own_row_freq`, the last two through `_own_terms`;
- `K0_cache` and `shifted_cache`; both lie in the store if there is one, and are emptied at the end if there is none (405-407);
- `info['K0_values']`, only if `info` and groups are given.

What is true of them:
- For a mode that is neither own nor has a port matrix: sizes n_y, n_ξ, n_x, the test functions ψ and their Gram matrix Γ. S, V, Ω are set to "none" (379-382). No other function reads them.
- For every other mode, with S, V the exact matrices of the geometry: the new S encloses SP, the new V encloses VP, Ω encloses C S P, and `OmV` encloses Ω above V. The y-columns are those of S and V, so the three Gram matrices N_ω, N_s, N_v of the y-columns of Ω, S, V (weight r/r̂) are taken over unchanged. K₀ is stored as an exact matrix (radius 0).
- For own modes also the conclusions of `_own_terms`.
- `info['K0_values']` has an entry for each own mode and for each mode with a port matrix, and for no other mode of this form. At (n, l) it is K₀, or its complex conjugate if (l, n) comes before (0, 0) in the order of pairs. It is the matrix itself, without rounding.
- The key of `shifted_cache` is the key of K₀. By the first four assumptions it determines S P, V P and C S P: it fixes n and K₀, and the store fixes the rest.

Covered: ball and floating-point arithmetic, with and without store. With floating-point arithmetic nothing is claimed; no certified leaf uses it.

**Computes.** For each mode the change of unknowns y = y' − K₀ x applied to the coefficient matrices: X ↦ [X_y, X_x − X_y K₀], then Ω = C S and the stack [Ω; V]. K₀ is close to the matrix that makes the coupling of y and x small. Each product is a ball product; the entries of C are exact.

**Why.** Take one mode. In the order of the code:
- *Geometry (377).* The sizes are those of the constructor by conclusion 1 of `geometry`; S and V are enclosed by conclusion 2, for k < 0 with conclusion 8.
- *A mode neither own nor with ports (379-382):* sizes, ψ and Γ are copied.
- *K₀ (384-389).* `data` gives a ball matrix that encloses K° (`K0_for`, conclusion (a)). The same K° serves for S, V and all matrices of `_own_terms`. For `info` line 388 adds 0 to K₀ or to its conjugate. This makes a new array and changes at most the sign of a zero. K₀ itself is only read.
- *New key (391-396).* By `_substitution` the new S encloses SP and the new V encloses VP. For Ω the rows of S are read with the matrix entry s as row and (degree p, unknown c) as column. The product with C, a ball matrix of radius 0, encloses Σ_s C_is (SP)_(s,p),c. Read back, this is the entry of CSP in row (i, p) and column c. `cat` puts Ω above V. The two `view` round nothing.
- *Known key (397).* The entry was made in the same store for a mode with the same n and the same six numbers. By conclusion (c) of `K0_for` it had the same K₀ bit by bit, so the same K°. Box, m, q, Q and `xi_volume` are fixed in the store, so S and V of the geometry were the same exact matrices. So the stored balls enclose SP, VP, CSP of this mode. The two tables of 370-371 live and end together.
- *y-columns.* The first n_y columns of P are (I; 0). So SP, VP and CSP have there the columns of S, V and CS. The matrices `yy_*` of `geometry`, conclusion 4, are their Gram matrices: the bases are orthonormal for the weight r/r̂, so a sum of |coefficients|² is the square of that norm.
- *Own modes (402).* `_own_terms` gets the geometry, the key and the two maps of this mode; its conclusions hold.
- *End (404-407).* `OmV` lists the fourth matrix. Without a store the two tables belong to this form alone. Emptying them leaves the matrices, which `geo` holds. ∎

**Used by.** `assemble` (1253). The new entries are read by the functions of the next sections, by `tail_terms`, `row_terms` and `_row_terms_part_B`, and by `cells/band_closing.py:124-146`. `info['K0_values']` is read by `equality_keys_of_matrices` (80) and through the summaries by `assembly/index_checks.py:1086-1110`.

**In Lean.** `_CellFormPart2._prepare_modes.contract` (`Audit/cells/cell_form.lean`; the two maps in `cells/CellFormFrame.lean`) is about lines 389-396 only, for one mode with a new key. It assumes that no failure is reported and that the balls gS, gV enclose S, V of the geometry. *Supplier: `geometry`, conclusions 2 and 8, by hand; `geometry.contract` in Lean is the Gram step only.* K₀ is any array of doubles. It concludes that the new S, V, Ω, OmV enclose SP, VP, CSP and CSP above VP, that the y-columns are those of S, V and CS, and the formula of the change of unknowns. Not in Lean, and shown by hand above: the loop, the call of `geometry`, lines 379-382, `K0_for`, `info['K0_values']`, the stored entry of a known key, the copies of the matrices `yy_*`, the call of `_own_terms`, the list `OmV`, and the emptying of the two tables.

**Open.** Nothing.

## `_CellFormPart2._own_terms` (lines 409-450)

**Assumes.**
- The balls of the geometry enclose, for the mode i: the energies E, E_ω and the matrix E_top of the a_vK-term; the Gram matrices G_ω, G_s, G_v of curl, gradient and velocity for the weight r; the row matrices y0, yV, yZ. *Contract of `geometry`; passed on at 402.*
- `shift` encloses X ↦ XP and `two_sided` encloses X ↦ P*XP. *Contract of `_substitution`; the caller `_prepare_modes` (390, 402) passes the maps made for this mode.*
- The numbers e, e_ω, a_vK, a_om, a_s, a_v, y_*, x_*, ω of the mode and z₁ are finite. *Supplied by the arithmetic: they enter as exact fractions, and an infinite number or "not a number" raises an error that nobody catches (`arith/balls.py:101`), so the run stops.* That these numbers are bounds of something is not needed here.
- In one store the key (n, weights) belongs to one K₀ and one geometry. *As in `_prepare_modes`.*
- Options read: the part, the presence of a store and of groups, `n_ports`, `frequency_form`.

**Concludes.** The outputs are `energy[i]`, the fields `pot`, `yg`, `yg_port`, `xpot`, `own` of the mode, `own_row_freq[i]`, and entries of the store. With P as above each is an enclosure of:
- `energy[i]`: P*(e E + e_ω E_ω − a_vK E_top)P. "None" in part A.
- `pot`: P*(a_om G_ω + a_s G_s + a_v G_v)P. "None" in part A.
- `yg`: P*(y_om G_ω + y_s G_s + y_v G_v)P, if groups are given, the part is not A, and there are ports or one of the three numbers is not 0. Otherwise "none". If there are no groups then the field has no l ≠ 0 and the three numbers are 0 (`cells/leaf_data.py:95, 137-145`), so nothing is left out.
- `yg_port`: the same with the three numbers of `y_port`, if the mode has them and has a port matrix. Otherwise the field does not exist; the readers (576, 644) ask in the same way.
- `xpot`: P*(x_om G_ω + x_s G_s + x_v G_v)P, if the mode has these numbers and the part is not A. Otherwise "none".
- `own`, if the mode has rows: (y0 + z₁ yZ)P + iω yV P in part AB, the first term in part A, the second in part B. The two parts add up to the whole.
- `own_row_freq[i]`: i yV P with the option `frequency_form`, otherwise "none". Then ω = 0 in the form (`cells/block_leaves.py:334`), and the frequencies enter later.

All modes of the cells have rows (`cells/leaf_data.py:380`), so the case without rows does not occur. The numbers are used exactly. Rounding is only in the balls.

**Computes.** With a store: the transformed matrices P*GP first, kept under (n, weights), then the combination with the numbers. Without a store: the combination first, then one transformation. Both enclose the same matrix. The kept matrices depend only on the geometry and K₀, so the key determines them.

**Why.** Sums, exact multiples and products of enclosures enclose the sums, multiples and products. X ↦ P*XP is linear, so the two orders give the same exact matrix.

**Used by.** `_prepare_modes` (402). `energy`, `pot`, `yg`, `yg_port`, `xpot` are read by `_own_and_cross_potentials` (548-593, 644), `own` by `row_terms` (1127), `own_row_freq` by `_finish_form` (`cells/elimination.py:601-602`).

**In Lean.** `_CellFormPart2._own_terms.contract` (`Audit/cells/cell_form.lean`; the steps in `cells/CellFormOwn.lean`) covers lines 417-450 for one mode. It assumes that no failure is reported, that a ball K0 encloses K° (*supplier: line 389 makes a ball of radius 0 from K0, and it encloses K°; `K0_for`, conclusion (a)*) and that the balls of the geometry enclose E, E_ω, E_top, G_ω, G_s, G_v, y0, yZ, yV (*supplier: `geometry`, by its page*). The numbers of the mode are fractions, so they are finite by their type (in the program: the error at `arith/balls.py:101`). The part, the store, the groups, the ports, the port matrix, the rows and `frequency_form` are parameters. It concludes the seven outputs as listed under Concludes. Not in Lean: the store (the model computes anew a matrix that the program keeps; that the key fixes this matrix is shown by hand, section `CellForm.memoized`), the reading of the numbers of the mode, and floating-point arithmetic.

**Open.** Nothing.

## `_CellFormPart2.xk_constant` (lines 457-490)

**Assumes.**
- S and V of the own mode j enclose the transformed coefficient matrices. *Caller: `_prepare_modes`, which runs before (1253, 1254, 1256).*
- β_s > 0 and β_v > 0. *Page `cells/leaf_data.md`, `charges` and `lower`, from conclusion 3 of `tail_budgets` (page `cells/budgets.md`): a budget is > 0 if its share is > 0. The shares are tested at `checks/mode_rule.py:24` (β_s, λ_s) and `checks/clauses.py:835-838` (β_v, λ_v), and all runs have the same shares (`count/count.py:108-109`). The modes with l < 0 have the numbers of (−n, −l) (`cells/leaf_data.md`, `mode`, "Mirror image"). Lowered numbers: test `cells/leaf_data.py:309`. Minima over several blocks are some of these numbers (`cells/block_leaves.py:143, 166-168`).* `checks/side_conditions.py:367` is only a second test, on budgets that another process forms again. The value 0 leads to a division by zero that nobody catches (`arith/balls.py:166`); a negative value would turn the sign of the term, and no line here would see it.
- r₂ − r₁, computed as a double, is exact. *Test: `cells/suprema.py:199-201`, for the box of the cell; also data check `assembly/index_checks.py:239-241`.*
- a_s, a_om, a_v are finite numbers. *They enter as exact fractions; see `_own_terms`.*
- The places of (ξ_j, x_j) in v are different. *`_offsets` (1361-1375).*

**Concludes.** The only outputs are F on the x-part of mode j, and one entry of the store. The value grows by
- −(20 A/β_s) c(Q+1) x_j* G_s x_j − (20 a_v²/β_v) c(Q) x_j* G_v x_j,

where A = max(a_s², (a_s + 2a_om)²), c(k) = ((r₂ − r₁)²/4)·k²/(4k² − 1), and c = 0 on a cell at the axis. G_s is the Gram matrix of the rows of S with degree Q in r (all 9 entries, all degrees in z), x-columns only; G_v the same for V with degree Q−1.

What the caller needs follows from this: the subtracted amount is at least
- (20/β_s) ‖(1 − P_Q) r̂ (a_s + a_om C*C) s‖² + (20/β_v) a_v² ‖(1 − P_{Q−1}) r̂ v‖²,

for the s and v of the x-part of mode j. The factors are exact fractions; rounding is only in the balls. The factor 20 is the inverse of the share 1/20 that the weights of `_xk_diagonal` leave free (they sum to at most 19/20).

It is called once for each own mode: in part B at 562, in part AB at 853, never in part A. The y-part of the mode is not touched: the bound is only for the x-part.

**Computes.** Off the axis, multiplication by r of a polynomial of degree ≤ N in r leaves the degrees ≤ N only through the top coefficient, and the coefficient of b_{N+1} in r b_N has the square c(N+1). At the axis r̂ = 1 and nothing leaves. The Gram matrices are kept under (n, weights); they depend only on S and V, so the key determines them.

**Why.** C*C has the eigenvalues 0 and 2. So |(a_s + a_om C*C)s|² ≤ A|s|² at each point. (1 − P_Q) r̂ s has only the coefficient √c(Q+1) · (coefficient of degree Q), for each degree in z. The same holds for v with Q−1.

**Used by.** `_own_and_cross_potentials` (562) and `_xk_diagonal` (853).

**In Lean.** `_CellFormPart2.xk_constant.contract` (`Audit/cells/cell_form.lean`) covers lines 469-490: without a reported failure the value grows by exactly the two terms, and only F changes. It assumes that balls enclose S, V of the mode and that the places of (ξ_j, x_j) are different (suppliers as under Assumes). `xk_constant.tail_bound` (`cells/CellFormOwn.lean`) shows that the subtracted amount is at least the two tail norms above. It is stated off the axis, for β_s, β_v > 0, with r₂ − r₁ exact, an orthonormal Legendre basis and Q ≥ 1; at the axis both sides are 0 (by hand). Not in Lean: the store of the two Gram matrices (the model computes them anew), and reading `mult.axis` and the box.

**Open.** Nothing.

## `_CellFormPart2._curl_pairing` (lines 492-499)

**Assumes.**
- S_j, V_j, Ω_j are enclosures of 9n_S, 3n_V and 3n_S rows with the same number of columns, and those of the mode i are the transformed matrices. *Callers: 611 (the matrices of the mode j times w_j, made at 608-609) and 669 (the matrices of the mode j).* So the sizes fit by construction. (The integer product tests the common size only after it is rounded up to full tiles, `arith/residue_product.py:419`; it is no supplier here.)
- `LG_low[a]` encloses L_a (9n_S × 3n_V) and `S_mult[a]` encloses Σ_a (3n_S × 3n_S). *Contract of `_field_tables` (277-315), called before (1252).*

**Concludes.** The only output is the returned ball matrix. It encloses

B = ½ S_i* L_a V_j − Ω_i* Σ_a Ω_j + ½ V_i* L_aᵀ S_j.

The transpose is without conjugation. If a = (label of i) − (label of j), B is the matrix of the ordered pair (i, j) in the potential of the coupled modes. The pair (j, i) gives B*, because the fields for −a are the conjugates of those for a and S_a is symmetric (*tests `cells/suprema.py:180-184`; data check `count/models_check.py:119-122, 140-141`*). No branch, no option.

**Computes.** Three products with the exact factor ½, added as balls. L_aᵀ is the matrix for −a, conjugated and transposed: the fields for −a are the conjugates of those for a, and the basis is real. Cutting off loses nothing: the left factors have degrees ≤ Q, and ≤ Q−1 for v.

**Why.** Enclosures of factors give an enclosure of the product, and the same for sums and exact multiples.

**Used by.** `_own_and_cross_potentials` (611), `_cross_port_columns` (669).

**Open.** Nothing.

## `_CellFormPart3._own_and_cross_potentials` (lines 505-647)

**Assumes.**
- The state and the enclosures of `_prepare_modes` and `_own_terms`. *Caller `assemble` (1253, 1254).*
- `add_pair(i, j, B, ½)` lets the value grow by Re(T_i* B T_j) without the part between y_i and y_j, enters the x-parts in t_i and t_j, and returns on request ½(B_yy + B_yy*). `add_col(i, c, B)` lets it grow by 2 Re(T_i* B η_c). *Contracts of these functions (177-214).*
- H_i is not set before. *Line 1330 sets it to "none". `_load_snapshot` restores only F, F_j and t_j. The other writers of H (line 254, `cells/band_closing.py:529`) run later.*
- The energies, the potentials, `yg`, `yg_port`, `xpot` and the three Gram matrices of the y-columns enclose Hermitian matrices. *`geometry` and `_own_terms`.*
- The port places of one block are different. *`port_matrices` (page `cells/columns.md`), conclusions 2 and 3.*
- The labels of the modes are distinct. *Caller: the blocks are L + d for distinct d (`cells/leaf_data.py:81, 93`), each with every n once (`cells/block_leaves.py:245`, `cells/block_zero.py:400-401`), and the extra modes lie in other blocks (`cells/leaf_data.py:104-105`). For the inner part A: section `CellForm.__init__`, Assumes.*
- With a harmonic a the list has −a, and the fields for −a are the conjugates. *Test `cells/suprema.py:180-182`; data check `count/models_check.py:119-122`, bit by bit on the stored fields.*
- `S_mult_cat` and `LG_low_cat` hold Σ_a and L_a side by side for all harmonics a that join two own modes, in the order of `pos_in_near`. *Contract of `_field_tables` (305-311).*
- Ports occur only with groups. *Page `cells/leaf_data.md`, `_mode`, "Ports without a shift stop the run"; with a shift there are groups (`cells/leaf_data.py:95`).* In part A there are no ports. *1479-1480.*
- A port matrix w_j has as many rows as T_j has entries. *Contract of `PaddedPortData.__getitem__` (96-100) with the heights of 1382-1384.* A long product does not test the inner length.
- A port matrix w_j has as many columns as its list of places. *`port_matrices` (page `cells/columns.md`), conclusion 4.* This is needed at 578, 615, 616 and 646. Another number is refused by the test `arith/balls.py:1164` in `add_col` (577, 612, 645), for w_i at 615 only later in the same step (645).

**Concludes.** The outputs are:
- F, and for own modes F_i, t_i, and H_i, which is set here for the first time (not in part A, where it stays "none");
- `energy[i]`, set to "none";
- `cross_port_work`, in part B, for `_cross_port_columns`;
- entries `pair_products` of the store;
- in part B also the entry of the store that `xk_constant` makes in the call at line 562 (two Gram matrices, `('mode_own', key of i, 'XC')`, line 486);
- the helpers `pending_products` (empty at the end), `last_seer`, `product_keys`, `product_hits`, which nobody else reads.

Write q[M] = T_i* M T_i; "without y-y" means that the term y_i* M y_i is left out. The value grows by the sum of the following:

1. *Own terms, in parts AB and B.* For each own i:
   - q[energy] + q[pot] without y-y − y_i*(A_om N_ω + A_s N_s + A_v N_v)y_i, with N_ω, N_s, N_v as in `_prepare_modes`;
   - −q[yg] without y-y − 2 y_i* yg y_i, if yg exists;
   - −z_i* xpot z_i, if xpot exists; z_i = (ξ_i, x_i) is the x-part.
2. *Coupling of own modes, in parts AB and A.* The sum over ordered pairs of own modes i, j with a = i − j a harmonic: Re(T_i* B T_j) without the y-y part, where B is the matrix of `_curl_pairing`. The y-y part is left out on purpose: the terms with A_om, A_s, A_v in item 1 are meant to pay for it. That they are large enough is not concluded here but in `Audit/Common/CellForm.md`: step 4 bounds all couplings between two y-parts at once, step 5 finds A_om, A_s, A_v as what remains to be paid, and step 7 treats the pairs from two blocks, and there y_i* yg y_i is needed twice, as in item 1. That proof stands on the hypotheses named there; see the section of `cell_form`, Open.
3. *Coupling to port matrices of other blocks, in part AB.* For own i and every mode j of another block such that a = i − j is a harmonic, j has a port matrix and is in reach: 2 Re(T_i* B w_j η). If i itself has a port matrix: −Re(η* w_i* B w_j η). In part B the same list of pairs is put into `cross_port_work`, sorted by block, and nothing is added yet.
4. *Own ports, in parts AB and B.* For own i with a port matrix, and M = yg, or `yg_port` if the mode has the numbers `y_port`: 2 Re(T_i* M w_i η) − η* w_i* M w_i η.
5. *Part B only:* the amount of `xk_constant` for each own mode.

So parts A and B together add the same as part AB, except items 3 and 5: their rest comes from `_cross_port_columns` and `_xk_diagonal`.

t_i holds the x-part of every mode j whose columns in F_i were changed. Port columns are not entered; the elimination takes them always (`cells/elimination.py:131-134`).

The round of the loop for the mode i writes no H_j with j ≠ i (lines 555, 585, 592). So H_i is still "none" when the round of i begins.

Rounding is only in the balls. The factors ½, −½, −1, 2 are exact.

**Computes.**
- Item 2 uses the shorter matrix B' = −Ω_i* Σ_a Ω_j + S_i* L_a V_j with the factor ½, added with its adjoint. For each j the matrices of all i that see it are stacked and multiplied by the stack [Ω_j; V_j].
- A stack is multiplied when the last own mode that sees j has been treated, or earlier in packets of 8 or more if (number of joining harmonics)·(number of own modes) > 400. So no pair is lost and none is counted twice.
- The key of a stored stack is (key of j, and for each i in order: key of i, harmonic). It determines the product and the order of its rows. It is used only when no packets are made.

**Why.** z_i = (ξ_i, x_i). Every sum is evaluated before one of its operands changes. The products enclose by `mm` and `hm`; their inner lengths stand in the section "What the calls into `arith/` hand on".

*Item 1, part B (545-562).* Let W = energy + pot − yg, without yg if it is "none". W° is Hermitian. Lines 557-558 add z_i\*W_zz z_i to F and W_yz to F_i, so the value grows by z_i\*W_zz z_i + 2Re y_i\*W_yz z_i = q[W] − y_i\*W_yy y_i. H_i is set to energy_yy − A_om N_ω − A_s N_s − A_v N_v − 2yg_yy. Together this is the first two lines of item 1. Line 561 adds the third. *Item 5* is the call 562.
*Item 1, part AB (585-593).* For i = j, f = ½ and Hermitian B, `add_pair` adds q[B] − y_i\*B_yy y_i and returns B_yy. It is called with B = energy, pot, −yg. H_i gets energy_yy − A_om N_ω − A_s N_s − A_v N_v, and then twice (−yg)_yy. Lines 589-590 subtract xpot as line 561 does. This is the same sum as in part B.

*Item 2, each pair once (596-640).* The labels are different, so an own i sees an own j for at most one harmonic a = i − j. The first loop (520-525) goes through i in rising order, so `last_seer[j]` is the last own i that sees j. At 624 each pair (i, j) is entered once under j. When i is the last one, its pair has just been entered, and the whole entry of j is taken out (630). Earlier an entry is taken out only in packets, and later pairs start a new one. So each pair is treated once, and nothing is left at the end.
*The product.* a is near, so block k = position of a in [−Ω_i\*Σ…] and in [S_i\*L…] belongs to a (`_field_tables`). The piece is [−Ω_i\*Σ_a, S_i\*L_a]. The pieces one below the other times [Ω_j; V_j] enclose the matrices B'_ij one below the other, with len T_i rows each. Lines 636-640 cut them in this order.
*The store.* Keys are used only without packets. Then all i that see j come together, in rising order, and the key (528-535) lists the same i and a in the same order, by the same loops. By `memoized` the matrix is an enclosure of the same product. If the key was there at 536, no piece is made (619); it is still there at 635, because nothing leaves the store during this function. This schedule of the own couplings (lines 596-641: pieces, stacking, packets, store) is argued here by reading and is not in Lean.
*The sum.* `add_pair` with ½ adds Re T_i\*B'_ij T_j − Re y_i\*(B'_ij)_yy y_j. It remains to replace B' by B. The fields for −a are the conjugates; the table A of `lg_tables` and the bases are real. So L_−a = conj(L_a). Put p = V_iT_i and g = S_jT_j. The number p\*L_aᵀg has the conjugate g\*conj(L_a)p = g\*L_−a p. So
Re T_i\*V_i\*L_aᵀS_jT_j = Re T_j\*S_j\*L_−aV_iT_i.
On the right stands the L-term of the pair (j, i), whose harmonic is −a. With (i, j) also (j, i) is a pair, because −a is in the list. So over all ordered pairs the sum of the terms ½V_i\*L_aᵀS_j equals the sum of the terms ½S_i\*L_aV_j, and Σ Re T_i\*B'T_j = Σ Re T_i\*BT_j. This holds for all T, also for (y, 0) in place of T. The difference of the two is item 2.

*Item 3, part AB (605-617).* `port_images` holds enclosures of V_jw_j, Ω_jw_j, S_jw_j. By `_curl_pairing` x encloses Bw_j, and `add_col` adds 2Re T_i\*Bw_jη. If i has ports, −½w_i\*x is added at (ports of i, ports of j) and its adjoint at the mirrored places, one after the other. So places that both lists contain get both. The sum is −Re η\*w_i\*Bw_jη. Each pair (i, j) comes once. *Part B (566-573):* the same three conditions choose the pairs, and `split_by_group` puts each into one group and keeps the order.
*Item 4 (574-578, 643-647).* With ports and groups, outside part A, yg exists; `yg_port` exists exactly if the mode has `y_port` (`_own_terms`). x encloses Mw_i. `add_col` adds 2Re T_i\*Mw_iη. Then −w_i\*Mw_i, a Hermitian matrix, is added on the ports of i.
*The lists t.* Item 1 changes only the columns of z_i in F_i; 559 or `add_pair` enters them. Item 2: `add_pair`. Items 3 and 4 change only port columns.

*In the words of `Audit/Common/CellForm.md`, section 4.* T = X + Y. Each q is a Hermitian form, so q(T, T) − q(Y, Y) = q(X, X) + 2q(X, Y). With this, items 1 and 4 are amount 1. 𝒫(T, T) = Σ Re T_i\*BT_j over the own pairs, and 𝒫 is symmetric (`_curl_pairing`). So item 2 is 𝒫(T, T) − 𝒫(Y, Y) = 𝒫(X, X) + 2𝒫(X, Y), amount 2. Item 3 is amount 3, and item 5 the second sum of amount 4. ∎ (The identity of item 2 and the sum of items 1 and 4 were also calculated once for random matrices.)

**In Lean.** `_CellFormPart3._own_and_cross_potentials.contract` (`Audit/cells/cell_form.lean`; steps also in `cells/CellFormPotentials.lean` and, for the calls of `add_into`, `cells/CellFormInto.lean`).

- *Scope.* The theorem is one round of the loop for one own mode i. It also concludes that H_j is unchanged for every j ≠ i (`.writes_only_H_i` says this without any assumption). So the next round may again assume zeros in its H_i, and `_CellFormPart3._own_and_cross_potentials.rounds` (`cells/CellFormRounds.lean`) chains the rounds of a list of own modes without repeats: the balls then enclose E plus the sum of the terms of the rounds, this sum is Hermitian, and H_j is unchanged for j not in the list. It assumes zeros in H_i at the start for the modes of the list, and for each round the assumptions of the contract. It says nothing on the lists t or on the zeros of F_j; for these one takes the contract round by round. That the list is the own modes, which modes and harmonics are in the lists, the reach test, the sorting into `cross_port_work`, the stacking, the packets and the store of `pair_products` are not in Lean; they are read. In part B the theorems say nothing about `cross_port_work`. The own pairs are taken one at a time, with B'. The separate theorem `_CellFormPart3._own_and_cross_potentials.coupling_sum` shows that over all ordered pairs B' gives the same sum as B. That the rounds together give these pairs, with one exact S, Ω, V for each mode, is by reading.
- *Assumptions and suppliers.* H_i holds exact zeros, which stands for "none" (line 1330). The places of (ξ_j, x_j) and of the multipliers are all different (`_offsets`). The balls of the energies, potentials, `xpot` and the three Gram matrices enclose Hermitian matrices (`geometry`, `_own_terms`), and `yg` or `yg_port` encloses a Hermitian matrix (`_own_terms`). The balls of S and V given to `xk_constant`, and the tables of i and j, enclose (`_prepare_modes`); those of L_a and Σ_a too (`_field_tables`). The port places have no repeats and w_j has that many columns (`port_matrices`, conclusions 2 to 4). w_j has len T_j rows (`PaddedPortData.__getitem__`). For `coupling_sum`: with (i, j) also (j, i) is a pair, and L_−a = conj(L_a) (`cells/suprema.py:180-182`, `count/models_check.py:119-122`, the real table of `lg_tables`).
- *What stands for the code.* `mm`, `hm`, `scale`, `accumulate` and `add_into` are any results with the properties of their pages; for `add_into` the property is that of `BallBackend.add_into.contract` (`Audit/arith/backends.lean`), for a complex matrix, and the backend object (`CellCalls.backend`) has it with the definition `BallBackend.add_into`. As in the program, lines 615, 616 and 646 call `add_into`. A run without report is shown only for arbitrary results with these properties.

**Used by.** `assemble` (1254). F, F_i, H_i, t_i are used by `_finish_form` (`cells/elimination.py:560-609`).

**Open.** Nothing. The program keeps the port images V_jw_j, Ω_jw_j, S_jw_j of a mode j when it first forms them (`port_images`, lines 606-609) and uses them again for every later own mode; the definition forms them again each time (`neighbourStep`). By `mm` both enclose the same exact matrices. Beyond what Scope names and this, the definition differs only where the program cannot come: in part A with a port matrix it performs item 4, while the program would fail at line 644 unless the mode has `y_port`. The inner part A is built without ports (1479-1480).

## `_CellFormPart3._cross_port_columns` (lines 649-690)

**Assumes.**
- `cross_port_work` holds, for each other block, the own modes i with the list of pairs (a, j): j has a port matrix, lies in this block, is in reach, and a = i − j. *`_own_and_cross_potentials` (566-573), which runs before (1254).*
- All modes j of one entry use the same port columns. *In part B an entry is one block l: test at 1516-1520, called at 1251. The columns depend only on the block (1406-1408).*
- The matrices of these modes are present. *`_prepare_modes` keeps them for every mode with a port matrix (379).*
- The port matrices are read as exact numbers, and w_j has as many rows as T_j has entries. *Contract of `PaddedPortData.__getitem__` (96-100, 1382-1384).*
- w_j has as many columns as its list of places. *`port_matrices` (page `cells/columns.md`), conclusion 4.* Too few columns would be refused at `arith/balls.py:1164`; columns too many could go unseen, because line 661 cuts them off.
- The port places of one block are different. *`port_matrices`, conclusions 2 and 3.*
- `_curl_pairing` as above. The key (key of i, and for each pair: key of j, harmonic) determines the stored matrix, also in its columns, since the order of the pairs is in the key. *`memoized`, row 671 of its table: the key of i fixes S_i, Ω_i, V_i (table `shifted`), and each pair fixes S_j, Ω_j, V_j, L_a, Σ_a. One store belongs to one cell and one field (test 1337-1340, `cells/block_leaves.py:278`).*
- The inner lengths of the products agree. A long product does not test this (`Audit/arith/backends.md`, `product_nt`). *By reading; len T_j = the number of entries of T_j:*
  - 671: on the left the matrices B side by side, with len T_j columns each; on the right the pieces of w_j one below the other, with len T_j rows each. Both run through the pairs in the same order.
  - 675: V_j, Ω_j, S_j have len T_j columns, and w_j has as many rows.
  - 681: for each pair in the same order, L_a has 3n_V columns and V_jw_j as many rows; Σ_a and Ω_jw_j have 3n_S; L_aᵀ and S_jw_j have 9n_S.
  - 684-685: S_i, Ω_i, V_i have 9n_S, 3n_S, 3n_V rows, as Z₀, Z₁, Z₂ below.
  - 689: w_i and x both have len T_i rows.

**Concludes.** Outputs: F, F_i for own i, and entries `cross_ports` of the store. The value grows, for each own i and each pair (a, j) in the list, by:
- 2 Re(T_i* B w_j η), and −Re(η* w_i* B w_j η) if i has a port matrix.

This is item 3 of `_own_and_cross_potentials`. Rounding is only in the balls. In part AB the list is empty and nothing happens; in part A there are no ports.

**Computes.** The port columns are treated in pieces of a fixed width, 256 columns or more (the last piece may be smaller); the size of a piece changes only time and memory. For one i and one piece: x = Σ_j B w_j, in one of two ways that enclose the same matrix.
- If the matrices B, side by side, are in the store or fit into it: their product with the stack of the w_j.
- Otherwise x = ½ S_i* Z₀ − Ω_i* Z₁ + ½ V_i* Z₂ with Z₀ = Σ_j L_a V_j w_j, Z₁ = Σ_j Σ_a Ω_j w_j, Z₂ = Σ_j L_aᵀ S_j w_j (a = i − j). The products V_j w_j, Ω_j w_j, S_j w_j are made once for each piece.

Then x is added on the port columns of the piece, and −½ w_i* x with its adjoint.

**Why.** Fix an entry of the list, that is one block, and an own mode i in it with its pairs (a, j).
- *Pieces (654-661).* The pieces [f, f + width) cut the common list of places without gap and without overlap. `chunk(j)` is the same piece of the columns of w_j; call it w_j'. η' are the port numbers at these places. So w_jη = Σ w_j'η' over the pieces.
- *First way (665-671).* The matrix [B_ij, …] side by side times [w_j'; …] one below the other is Σ_j B_ijw_j'. The matrix is enclosed by `_curl_pairing`. The key gives the mode i, and for each pair in order the mode j and a; so it determines the matrix. If the store has no room, `memoized` returns the matrix without keeping it.
- *Second way (673-685).* `images` holds V_jw_j', Ω_jw_j', S_jw_j'. It is made anew for each piece (658). The three products are Z₀ = Σ L_aV_jw_j', Z₁ = Σ Σ_aΩ_jw_j', Z₂ = Σ L_aᵀS_jw_j', summed over the pairs. The turned table at 680 is Lᵀ without conjugation, as in B. By the formula of B, ½S_i\*Z₀ − Ω_i\*Z₁ + ½V_i\*Z₂ = Σ_j B_ijw_j'.
- *Adding (686-689).* In both ways x encloses Σ_j B_ijw_j'. `add_col` adds 2Re T_i\*xη'. If i has ports, `add_sym` with −½ adds −½η\*w_i\*xη' and its conjugate, together −Re η\*w_i\*xη'. The two steps of `add_sym` run one after the other, so common places get both.
- *Sum.* Over the pieces and the pairs this is the conclusion. Each pair stands in one entry only (`split_by_group`).
- *Other parts.* The list is filled only at 573, that is in part B, and there a store exists (1334). In the other parts the loop is empty. ∎

**In Lean.** `_CellFormPart3._cross_port_columns.contract` (`Audit/cells/cell_form.lean`).

- *Scope.* The theorem is the loop over the pieces for one own mode i of one block, with any list of pairs. The loops over blocks and modes, the reuse of the products V_jw_j, Ω_jw_j, S_jw_j between modes, and that the list is the one of lines 566-573, are read. The way of each piece (matrix out of the store, matrices made now, three sums) is arbitrary.
- *Assumptions and suppliers.* The width of a piece is positive (line 656). The port places have no repeats (`port_matrices`). All modes j of the list have the same port places (test 1518-1520, called at 1251; lines 1406-1408). The balls of i, j, L_a, Σ_a enclose (`_prepare_modes`, `_field_tables`). w_j and w_i have len T rows and as many columns as places, and their balls enclose (`PaddedPortData.__getitem__`; `port_matrices`, conclusion 4). A matrix out of the store encloses the matrices B side by side (`memoized`, row 671). The places of the (ξ_j, x_j) are different (`_offsets`).
- *What stands for the code.* `mm`, `hm`, `scale` and `accumulate` are any results with the properties of their pages; `add_col` and `add_sym` are written out as `accumulate` steps. A run without report is shown only for such arbitrary results.

**Used by.** `assemble` (1255).

**Open.** Nothing.

## `_CellFormPart3._xk_diagonal` (lines 692-853)

**Assumes.**
- S, V of the own modes are the enclosures of `_prepare_modes`. *Caller `assemble` (1253, 1256).*
- `mult` (a `FieldMultiplier`) encloses the coefficients of r̂ f b_j c_l and r̂ r f b_j c_l up to the output degrees that are asked for. *Contract of `FieldMultiplier` (`cells/field_products.py:29-61`).*
- With a harmonic a the list has −a, and the fields for −a are the conjugates. *Test `cells/suprema.py:180-182`; data check `count/models_check.py:119-122`.* The Gram matrices for −a are taken from those for a, so this is needed. The list of low places `ix_low_v` is set. *`_field_tables` (284).*
- The places of (ξ_j, x_j) in v are different. *`_offsets` (1361-1375).*
- The numbers of the targets are positive: β_s, β_v of modes, Lam_s, Lam_v of band modes. *β as in `xk_constant`. Band modes: the numbers are given only if they are > 0 (`cells/budgets.py:146, 151`, required at `cells/leaf_data.py:276`), lowered ones by the test at `cells/leaf_data.py:309`; minima over blocks are some of these numbers (`cells/block_leaves.py:143, 166-168`).*
- 0 < θ_B < 1. *Data check `checks/mode_rule.py:61` for the options of block 0; `count/count.py:108` demands the same value in all runs.* r_low = r₁, or 1 at the axis (1311).
- Lam_v is "none" only if |k| ≥ 2. *Test in `cells/budgets.py:137-146`.* So (|k| − 1)² ≥ 1.
- If j + a is neither a mode nor a band mode of the form, then its block lies outside the range of blocks of the cell, and this pair needs no term here. *Caller: `cells/leaf_data.py:93, 391-398`; data check of the band list `assembly/index_checks.py:1056-1064`.* For a part A made for several blocks together: section `_load_snapshot`, "No term is missing in A′".
- Each factor c below is 0 or at least 2^-1023. *For the β: later test `checks/underflow.py:206` (all products that make the budgets are below 1e300, so β < 3e300; page of that file, section `cell_range`, conclusion 7), demanded at `checks/underflow_stage.py:42`. So c₁ and c₂ of a mode are at least 1/(1.2·10³⁰¹), since w_s, w_v < 1. For a band mode: later test, `checks/side_conditions.py:616-622`, demanded at 736-738 there. By the page of `checks/underflow.py`, section `cell_range`, conclusion 9, c₁ and c₃ are then above 10⁻²⁰¹. So the whole item holds in a run that ended with PASS. That the end needs these tests, that they treat the same numbers and that there is no circle is shown there too: the rerun does not read the leaves.* The table below has a third row with other factors; it is not used, as said there.

**Concludes.** Outputs: F on the x-parts of the own modes; `w_alpha` = the pair (w_s, w_v); `info['shares']`, if `info` is given, gets two more tables at its end, first w_s, then w_v (760-763); entries `w_alpha`, `harmonic_gram`, `xk_gram` of the store; one entry of the global table `MULT_CACHE` for floating-point numbers, used only for proposals. In part B the function returns at once and changes nothing.

*The weights.* There are two tables, w_s and w_v. Each weight is an exact fraction ≥ 2^-30, and each table sums to at most 19/20 (test at 764, on fractions). In one store the tables are the same for all blocks. They are proposals: nothing else is assumed about them. Later the largest weight of each harmonic over all blocks of the cell (and over a and −a) is taken, for w_s and for w_v separately, and these largest weights must sum to at most 19/20 (`assembly/index_checks.py:1150-1168`).

*The value.* For a harmonic a put
- A_s(a)(s, v) = (1 − P_Q) r̂ (−C* S_a C s + ½ L_{G_a} v),
- A_v(a)(s) = (1 − P_{Q−1}) r̂ L_{G_a}ᵀ s,
- Y(a)(s) = (1 − P_Q) r̂ r L_{G_a}ᵀ s.

For each own mode j, with s and v of its x-part, the value grows by
- −Σ_a ( c₁ ‖A_s(a)(s, v)‖² + c₂ ‖A_v(a) s‖² + c₃ ‖Y(a) s‖² ),

where c₁, c₂, c₃ depend on the target t = j + a and are at least the exact numbers of this table:

| target t | c₁ | c₂ | c₃ |
|---|---|---|---|
| a mode of the form | 1/(β_s w_s) | 1/(4 β_v w_v) | 0 |
| band mode, Lam_v "none" | 5/(4 r_low θ_B Lam_s w_s) | 0 | 5/(4 r_low θ_B Lam_s (abs(k) − 1)² w_v) |
| band mode with Lam_v | 1/(r_low θ_B Lam_s w_s) | 1/(4 r_low θ_B Lam_v w_v) | 0 |
| neither | 0 | 0 | 0 |

The third row needs |k| < 2. A band mode has |n| > J ≥ 0 (`cells/leaf_data.py:391-398`), and m = 19 (`checks/clauses.py:345-349`), so |k| ≥ 19. Lam_v is then "none" (`cells/budgets.py:137-146`): a band mode falls under the second row, and the third row is not used.

In part AB the function also calls `xk_constant` for each own mode; in the other case part B does that (562).

**Computes.**
- The Gram matrices of A_s(a), A_v(a), Y(a), for one of a, −a; the other one is the conjugate matrix. The output degrees go up to Q + d + 2 in r and Q + d in z. That is the full degree of the products (with the additional factor r in Y), so nothing is cut off.
- c as a fraction, then as a double c' = RN(RN(c)·(1 + 2^-51)).
- For each own mode the matrix X = Σ_a c' · Gram, then U*XU with U = [S; V], x-columns only. This is subtracted from F.
- The weights: norms of the two matrices A_s and A_v (the term with Y takes the weight w_v) in floating-point numbers, normalised to the sum 0.9, and rounded to (⌊2^30 v⌋ + 1)/2^30.
- The key of a stored U*XU is (key of j, and for each harmonic in order: the numbers of the target, or "none"). The weights, θ_B and r_low are not in the key. They are the same within one store: the weights are kept there, θ_B is an option of the whole run (`cells/block_leaves.py:247`, `cells/block_zero.py:403`), and r₁ is in the header.

**Why.** z is the x-part (ξ, x) of an own mode j.

*The weights (742-765).* The norms are roots of sums of squares: ≥ 0, infinite or not a number. v = 0.9·norm/(sum, at least 10⁻³⁰⁰) is ≥ 0 or not a number; in the second case, and if it is infinite, Python stops with an error at the change to a whole number. So each weight is a fraction (⌊2^30 v⌋ + 1)/2^30 ≥ 2^-30. Line 764 tests the two sums with exact fractions. A store keeps the first tables (757-758), so all blocks have the same.

*The factors (770-787)* are formed as exact fractions. With f = 1/(r_low θ_B) and 1/4 for the free number of the program, 1 + 1/4 = 5/4 and (1 + 4)/4 = 5/4. This gives the table, row by row. All divisors are > 0 by the assumptions. c₃ ≠ 0 occurs only for a band mode with Lam_v "none"; if there is none, the third Gram matrix is left out and nothing is lost.

*Rounding upwards (811-812).* c' = RN(RN(c)·(1 + 2^-51)); 2^-51 = 4u. Python rounds a fraction to the nearest double (*specification: `Audit/Common/Assumptions.md`, section 8, L10; source of Python 3.13*).
- c = 0 gives 0.
- c ≥ 2^-1022: RN(c) ≥ c(1 − u), so c' ≥ c(1 − u)²(1 + 4u) = c(1 + 2u − 7u² + 4u³) ≥ c.
- 2^-1023 ≤ c < 2^-1022: with η = 2^-1074, RN(c) = Mη with 2^51 ≤ M ≤ 2^52, and RN(c) ≥ c − η/2. The exact product is Mη + M·2^-51·η ≥ (M + 1)η. This is a double, so c' ≥ (M + 1)η ≥ c + η/2.
- c too large for a double: Python stops with an error that nobody catches. If only c' is infinite, its ball (+∞, 0, 0) says x ≥ 0 and encloses c itself (`BallBackend.data`, conclusion 2).

So each entry of the table of factors encloses a number c̃ ≥ c.

*Why the lower limit of c is needed:* for c < 2^-1024 the factor 1 + 2^-51 changes nothing after rounding, so c' = RN(c) can lie below c, by at most 2^-1075. Example, calculated with exact fractions: Lam_s = 1.7·10³⁰⁸, θ_B = 1/2, r_low = 8, w_s = 943719/2²⁰ give c₁ ≈ 2.04·10⁻³⁰⁹, and c' lies below it by 0.22·2^-1074. The data check of the weights alone (`checks/mode_rule.py:51`, only "finite") would allow this. The later test named under Assumes excludes it.

*The matrices of the tails (716-738).* φ_p are the basis functions, φ_q those of degree ≤ Q.
- `mult` is called with n_in = Q+1, jr = Q+d+3, jz = Q+d+1. By its conclusion 2 it gives all coefficients of r̂r^x·f·φ_q, since the degree is at most Q+d+2 in r and Q+d in z. The place p = (j, l) has the number j·jz + l. `tail_s` lists the places with j > Q or l > Q, `tail_v` those with j ≥ Q or l ≥ Q. To take only these rows is to apply 1 − P_Q or 1 − P_(Q−1).
- 710, 723: the row (s, t) and column (b, c) of the fixed table is C_bs C_ct. Times the coefficients of S_a(b, c) this gives those of (C\*S_aC)(s, t), since C is real. 724: rows (s, p), columns (t, q), the order of S.
- 719: the 27×9 table has the rows (s, c) and gives the coefficients of (L_G e_c)(s) (`lg_tables`).
- A_s (726-729) = [−C\*S_aC, ½L_G], rows (s, p) with p in `tail_s`; in the second part only the columns (c, q) with q of degree < Q, the order of V. So A_s·(coefficients of s and v) = the coefficients of A_s(a)(s, v).
- A_v (730): rows (c, p), p in `tail_v`, columns (s, q): the coefficients of A_v(a)(s). Y (736-737): the same with x = 1 and `tail_s`.

The basis is orthonormal for the weight r/r̂, so the sum of |coefficients|² is ‖·‖². `hm` encloses the Gram matrices 𝐆₁ = A_s\*A_s, 𝐆₂ = A_v\*A_v, 𝐆₃ = Y\*Y. `view`, `cat` and the signs round nothing.

*The harmonic −a (820-828).* All its fields are conjugate and the tables are real, so its Gram matrices are the conjugates. `Ball.conj` is exact, and `evaluate` writes new arrays. The list `upper` has one of a, −a, and (0,0) once. With a the list has −a (assumption). So each harmonic of the list comes in exactly one packet, and no other one comes.

*The sum (829-837).* The Gram matrices are written as rows, in row order. Row j of X_s encloses Σ_a c̃₁𝐆₁(a), row j of X_v encloses Σ_a (c̃₂𝐆₂(a) + c̃₃𝐆₃(a)).

*The form (839-851).* U = [S; V], columns of z. Uz = the coefficients of s and v of the x-part. X is row j of X_s read as a square matrix. On its first 9n_S places, those of s, row j of X_v is added; this changes X_s, but each row is used once. So U\*XU encloses U\*X°U, and
z\*U\*X°Uz = Σ_a ( c̃₁‖A_s(a)(s, v)‖² + c̃₂‖A_v(a)s‖² + c̃₃‖Y(a)s‖² ).
It is subtracted from F at the places of z. X° is Hermitian. This is the first sum of amount 4 (`Audit/Common/CellForm.md`, section 4), with factors c̃ ≥ c. The squares are ≥ 0, so larger factors only make the value smaller.

*The key (789-803).* The key of j determines S and V. For each harmonic, in a fixed order, the key has the numbers of its target: three entries for a mode, four for a band mode, "none" otherwise. They determine c' together with the weights, θ_B, r_low and m, which are fixed in the store. So the key determines an exact matrix U\*X°U. A key that is not in the store at 805 has its row in X_s; one that is there stays there, because nothing leaves the store during this function.

*Parts.* In part B line 696 returns. In part AB `xk_constant` is called for each own mode (853). ∎

**Used by.** `assemble` (1256). `w_alpha` is read by `_finish_form` (`cells/elimination.py:577`); `_load_snapshot` (1491-1495) reads the copies of the tables of part A that `_finish_form` made, not `w_alpha`. `info['shares']` is read by `cells/block_leaves.py:350`.

**In Lean.** `_CellFormPart3._xk_diagonal.contract` (`Audit/cells/cell_form.lean`; the steps also in `cells/CellFormOwn.lean`) covers lines 692-853. It assumes, with suppliers:
- the outputs of `mult` enclose the exact coefficients, for every harmonic (*`FieldMultiplier.__call__`; for −a they are the conjugates*);
- balls enclose S, V of the modes (*`_prepare_modes`*);
- different harmonics have different labels, −a is in the list and its fields are conjugate (*`cells/suprema.py:180-182`; `count/models_check.py:119-122`*);
- the packets cut the list `upper` (*820-823*); the switch `has_s_only_band` is as set (*711*);
- the places of (ξ_j, x_j) are different (*`_offsets`*);
- r_low > 0 and θ_B > 0 (*1311; `checks/mode_rule.py:61`, `count/count.py:108`*);
- the numbers of the targets are positive, and |k| ≥ 2 if Lam_v is "none" (*`cells/budgets.py:137-151`, as under Assumes*);
- a stored U\*XU encloses the matrix of this run (*section `CellForm.memoized`, by hand*);
- no failure is reported;
- only for the exact factors c: each is 0 or at least 2^-1023 (*the later tests under Assumes*).

It concludes that the value grows by the sum above with factors c̃, and under the last assumption by at most the same sum with the exact factors c. Not in Lean: how the weights are computed (in the model they are any fractions (k+1)/2^30 with sums at most 19/20), the stores of `w_alpha` and `harmonic_gram` (computed anew), `info['shares']`, the choice of the target from `index_of` and `band_of`, and that the norm of the coefficients is the norm on K (orthonormal basis). The theorems `nothing_cut_off`, `asX_function`, `ltX_function` and `tail_rows` (`cells/CellFormOwn.lean`) link the matrices of coefficients to the functions.

**Open.** Nothing.

## `_CellFormPart4._row_tables` (lines 860-889)

**Assumes.**
- `mult` as in `_xk_diagonal`, here with inputs of degree ≤ q. *Contract of `FieldMultiplier`.*
- q + 2 ≤ Q. *Test `cells/cell_geometry.py:299`, passed when the constructor made the geometries (1307).* It is needed for `ix_low_q`, and for the size of the tables in `FieldMultiplier`.
- The fields W and O of the cell are exact coefficient tables. *Caller: the stored fields of the cell; finite numbers by the data check `count/models_check.py:99-102, 138`.*
- One store is used for one set of fields. *As in `_prepare_modes`.*

**Concludes.** The outputs are fields of the form object:
- Sizes: `jr` = max(q + d + 3, Q + 1), `jz` = max(q + d + 1, Q + 1), `nj` = jr·jz.
- `low_s_mask`, `low_v_mask`: the places with both degrees ≤ Q, respectively ≤ Q − 1.
- `W_rows`: for each harmonic a in the order of the list, and each of the six components (three of W, then three of O), an enclosure of the nj × (q+1)² matrix that takes the coefficients of a polynomial p of degrees ≤ q to those of r̂ · conj(f_a) · p. All output degrees are present: the largest are q + d + 1 in r and q + d in z.
- `W_rows_r`: the same with r̂ r in place of r̂ (largest degree q + d + 2 in r), if there are band modes. Otherwise "none"; then nobody asks for it, because only `band_terms` does (`cells/band_closing.py:113`).
- `ix_low_q`: the places of the degrees ≤ q among the degrees ≤ Q, in the order of the inputs of `W_rows`.
- `harmonic_pos`, `band_keys`: the place of each harmonic, and the labels of the band modes.
- Empty tables: `test_phi`, `seen_pairs`, `pending_need`, `_masked_row_index`, and `row_W`, `row_O`, `row_Or`. The last three share the list `pending_need`: a missing entry runs the last function of this list (107-116).
- Entries `rows_W`, `rows_W_r` of the store. These two names have no further key: they depend only on the fields and on what the header test covers.

**Computes.** Products of the exact field coefficients with tables of integrals of three basis functions.

**Why.** The degree of r̂ is at most 1 and that of r̂ r at most 2. So the products have the degrees given above, which are below jr and jz.

**Used by.** `assemble` (1257). The tables are read by `need`, `rows_against`, `tail_terms` and `cells/band_closing.py:92, 119-139`.

**Open.** Nothing.

## `_CellFormPart4.n_set` (lines 891-893)

*The list calls this glue. Keys of stored matrices rest on it, so it gets a short contract.*

**Assumes.** The argument is a list of numbers of modes of this form. *Callers 1017 and `cells/band_closing.py:197`: own modes that see one mode s.*

**Concludes.** One output: the set of the first labels n of these modes. It has no order. Nothing is changed. If all modes of the list are own modes, then the set determines them, since an own mode is fixed by its n. If the own modes stand by rising n (Assumes of `tail_terms`), the set also determines their order in the list, and so the order of the rows and columns of a matrix that is kept under it.

**Computes.** No arithmetic.

**Why.** All own modes have the same l: with groups the group number is l (`cells/leaf_data.py:216`), and without groups the field has no shift, so the list has one block only (`cells/leaf_data.py:93, 95`). And labels are distinct (`CellForm.__init__`). ∎

**Used by.** 1017, for the key of `leak`; `cells/band_closing.py:197`, for the key of the band squares.

**Open.** Nothing.

## `_CellFormPart4.masked_rows` (lines 911-918)

*The list calls this glue. The order of the rows in several products rests on it, so it gets a short contract.*

**Assumes.**
- `mask` is a table of truth values of the size jr × jz. *Callers: `low_s_mask`, `low_v_mask` or the opposite of one of them, made at 866-869.*
- `copies` is the number of components of the matrix whose rows are picked, and this matrix has copies·nj rows in the order (component, degree j in r, degree l in z). *Callers: 3 at 977, 978, 1013 (contract of `need`); `cells/band_closing.py:119, 120, 414` are for that page.*

**Concludes.** One output, a list of places on the card: k·nj + j·jz + l for k = 0, …, copies − 1 and all (j, l) that the mask marks. The list is strictly increasing, so the rows come in the order (component, j, l), and no place occurs twice. In particular:
- with `low_s_mask` the picked rows have the order of the rows of Ω: component, then j(Q+1) + l with j, l ≤ Q;
- with `low_v_mask` they have the order of the rows of V: component, then jQ + l with j, l < Q;
- a mask and its opposite together give each row once.

Changed: the table of lists already made gets an entry.

**Computes.** Whole numbers only. The key of the table is (bytes of the mask, copies). It is enough, because the sizes jr, jz are fixed for one form and the table is made anew at 870.

**Why.** The numbers of the marked places come in rising order when the mask is read row by row, and each is below nj. ∎

**Used by.** 977, 978 (`rows_against`), 1013 (`tail_terms`); `cells/band_closing.py:119, 120, 414`.

**Open.** Nothing.

## `_CellFormPart4.need` (lines 920-948)

With it goes its part `_cross_rows` (950-965).

**Assumes.**
- `W_rows`, `W_rows_r`, `ix_low_q`, `harmonic_pos` as `_row_tables` gives them. *Caller `assemble` (1257), before every call.*
- `with_r` is asked for only if there are band modes. *Callers: 976 and 1012 do not ask; `cells/band_closing.py:113` treats a band mode.*
- For each pair (i, s) the difference a = (label of i) − s is a harmonic. *Callers: the targets are made as label − a (1121, 1148-1149, 1188), and at 1006 and `cells/band_closing.py:88` the pairs are taken from `seen_pairs`.* Otherwise an error that nobody catches stops the run.
- The mode i has rows. *All modes of the cells have them (`cells/leaf_data.py:380`).*
- `rows['phi']` encloses the three components of the test functions ψ of the mode i, all degrees ≤ q. *Contract of the geometry (`cells/cell_geometry.py:699-738, 756-757`).* They depend only on n.

**Concludes.** Nothing is returned. The outputs are entries of `row_W`, `row_O`, of `row_Or` if `with_r`, and of `test_phi`. For each pair (i, s) with a = i − s these are enclosures of matrices with one column for each test function ψ of i, and rows (component, degree in r < jr, degree in z < jz):
- `row_W[(i, s)]`: the coefficients of r̂ (conj(W_a) × ψ);
- `row_O[(i, s)]`: the coefficients of r̂ (ψ × conj(O_a));
- `row_Or[(i, s)]`: the coefficients of r̂ r (ψ × conj(O_a)).

Nothing is cut off. Entries for other pairs are not changed. An empty list of pairs does nothing.

**Computes.** The pairs are sorted by the number of test functions and treated in batches of at most 16. For each batch the products of all six components of the fields with all three components of ψ are made. `_cross_rows` then forms, for the component c, a_{c+1} ψ_{c+2} − a_{c+2} ψ_{c+1} (indices modulo 3), with the opposite sign for O. Sizes are tested in the product (`arith/balls.py:1114-1115`).

**Why.** ψ has degrees ≤ q, so taking only these rows of ψ loses nothing. The rest is the formula of the vector product, with enclosures of all factors.

**Used by.** `rows_against` (976), `tail_terms` (1012), and `cells/band_closing.py:113`. The last call is put into `pending_need` and runs when an entry is missing.

**In Lean.** `_CellFormPart4.need.contract` (`Audit/cells/cell_form.lean`). The definition is one batch of `need` with `_cross_rows`. Its inputs are, for each pair, the rows of `W_rows` (and of `W_rows_r`) and the three components of `phi`. `_CellFormPart4.need.meaning` (`cells/CellFormRows.lean`) says what the outputs are as functions.

- *Assumptions and suppliers.* `W_rows`, `W_rows_r` and `phi` are balls that enclose exact matrices (`_row_tables`; the geometry). q ≤ Q (`cells/cell_geometry.py:299`). `short_product_batch`: `arith.MatrixCalls.batch_plain.contract` (`Common/MatrixCallsBatch.lean`).
- *What the meaning also assumes.* The contract says nothing about functions or integrals. `need.meaning`, which says that the outputs are the coefficients of the cross products with no degree cut, assumes that the row tables multiply correctly (`_row_tables`) and that `phi` is zero above degree q (the geometry fills it up with exact zeros, `cells/cell_geometry.py:756-757`).
- *Left out, by reading only.* The grouping by number of rows and into batches of 16; the choice of the harmonic of each pair; the store `test_phi`; writing into `row_W`, `row_O`, `row_Or`; the empty list; what the assumptions "the mode has rows" and "a is a harmonic" prevent.

**Open.** Nothing.

## `_CellFormPart4.rows_against` (lines 973-983)

**Assumes.**
- For each (s, X) in the list, (label of i) − s is a harmonic, and i has rows. *Callers 1157, 1159, 1197; see `need`.*
- X encloses a matrix with 3n_S + 3n_V rows, in the order of [Ω; V]. *Callers: `OmV` of a mode (1157, 1197), or its product with a port matrix (1159).* So the number of rows is right by construction.
- At the time of the call nobody needs the present entries of `row_W`, `row_O`, `row_Or`, nor the list of postponed calls. *Callers: they run inside `row_terms`; `tail_terms` and `band_terms` run at other times (1232-1244) and fill the tables anew.*

**Concludes.** Returned: a list with one ball matrix for each (s, X), in the same order. It encloses R*X, where R has the coefficients of r̂(conj(W_a) × ψ) with degrees ≤ Q, and below them those of r̂(ψ × conj(O_a)) with degrees ≤ Q − 1. If X = [Ω_s; V_s], then u* R* X x is the exact integral over K of the field part of the rows of i (test function ψ u) against the curl and the velocity of the mode s. Cutting R off at these degrees loses nothing, because Ω and V have no others.

Side effects: `row_W`, `row_O`, `row_Or` and `pending_need` are emptied. `test_phi` may get entries; they stay valid.

**Computes.** `need` for all pairs, then the rows of low degree are picked out by `masked_rows` in the order (component, degree in r, degree in z). This is the order of the rows of Ω and V. Then one product R*X for each s.

**Why.** The basis is orthonormal for the weight r/r̂. So the integral with weight r of the product of two polynomials is the sum over their coefficients, one of them after multiplication by r̂. Degrees that the second factor does not have contribute 0.

**Used by.** `row_terms` (1157, 1159) and `_row_terms_part_B` (1197). At 1197 the results are kept in the store; the key holds n of the row mode, the harmonics and the keys of the modes s, and so it determines the matrix. Line 1157 forms such a key too, but it is reached only in part AB, where there is no store (1334).

**In Lean.** `_CellFormPart4.rows_against.contract` (`Audit/cells/cell_form.lean`). The definition is one product R\*X for one (s, X), with `row_W` and `row_O` as inputs that enclose any matrices. The theorem gives the enclosure and the split into the Ω part and the V part. `_CellFormPart4.rows_against.integral` (`cells/CellFormRows.lean`) gives the integral.

- *Assumptions and suppliers.* `row_W`, `row_O` and X enclose exact matrices (`need`; `_prepare_modes`, with the port matrix at 1159). `hm` is any result with the properties of its page. For the integral: an orthonormal, integrable basis for the weight r/r̂ (the basis of the cell, page of `cells/cell_geometry`); `row_W` and `row_O` hold the coefficients of r̂ times the cross products (`need` and `need.meaning`, joined by hand); X has the rows [Ω; V].
- *Left out, by reading only.* The call of `need` for all pairs; the emptying of `row_W`, `row_O`, `row_Or` and `pending_need`; `test_phi`; the list of results in order.

**Open.** Nothing.

## `_CellFormPart4.leak` (lines 985-998)

**Assumes.**
- `seers` is a list of distinct own modes. *Callers: 1031-1034 with the list of 1006, and `cells/band_closing.py:194-197` with own modes only.* For other modes the row numbers would overlap.
- X, or the matrix that the function X returns, has one column for each row unknown of the seers, in this order. *Same callers.* Another number of columns is refused by `accumulate` (`arith/balls.py:1164`).
- The key `ck` determines X*X within one store. *Callers: the key holds the kind of the target s, its n, its l relative to the own block, the part of the rows, and the set of the n of the seers. The matrix depends only on these and on the fields: the seers all lie in the own block, and their order is always by rising n, because the lists of modes are made so (`cells/block_leaves.py:234, 245`, `cells/block_zero.py:397-401`) and the seers are taken in the order of the list (1006, `cells/band_closing.py:88`).* The order is not in the key and is not tested; it holds by these lines.
- f is a finite number; it is used as an exact fraction. That f is large enough for an estimate is not assumed; it is a matter of the callers.

**Concludes.** Outputs: F on the rows of the seers, and one entry of the store. The value grows by −f ‖X u‖², where u are the row unknowns of the seers in the order of the list. Rounding is only in the balls. Nothing is returned. An empty list does not occur (1007, `cells/band_closing.py:193`).

Every call in the program gives `ck`, so the last lines (996-998), without a key, are reached by no call.

**Computes.** The Gram matrix X*X, taken from the store or made, times −f, added to F.

**Why.** X*X encloses the exact Gram matrix by the contract of the product; the factor is exact.

**Used by.** `tail_terms` (1031, 1033) and `band_terms` (`cells/band_closing.py:194-197`).

**Open.** Nothing.

## `_CellFormPart4.tail_terms` (lines 1000-1035)

*Notation for the sections below*, in addition to that of the introduction and of `_prepare_modes`. A line number without a file belongs to `cells/cell_form.py`.
- l is the own block. u_i are the multipliers of the rows of the mode i, ψ_i its test functions, Γ_i their Gram matrix. A row i *sees* the mode s if a = (label of i) − s is a harmonic of the fields.
- For such a pair, W_is u_i means r̂(conj(W_a) × ψ_i u_i) and O_is u_i means r̂(ψ_i u_i × conj(O_a)), as polynomials with all their degrees.
- R_ij is the matrix with u_i\*R_ij T_j = the integral over K, weight r, of the field part of the rows of i against the curl and the velocity of the mode j. It is the product that `rows_against` describes, with X = [Ω_j; V_j].
- α_s is the share of the own block in the mode s. M_ig is the closing matrix for the row mode i and the source block g (`closing_inverse` on the page of `cells/band_closing.py`). ρ_i is the port matrix of the rows of i. *Near* means that `ports_reach` says yes.

**Assumes.** The argument is a mode s = (s₀, s₁) of the list of modes.
- All own rows that see s are registered in `seen_pairs`. *Caller: `_drive` (1243) is the only one, and its section concludes this.*
- `row_W`, `row_O` enclose the coefficients of W_is and O_is, and no degree is cut off. *Contract of `need` (920-948).*
- λ_s > 0 and λ_v > 0 for the mode s. *As for β_s, β_v in `xk_constant`: page `cells/leaf_data.md`, `charges` and `lower`. The value 0 stops the program with a division by zero (`arith/balls.py:166`).*
- α_s > 0 if an own row sees s. *Caller: `cells/leaf_data.py:199-207` gives each block that sees s a positive share; data check `assembly/index_checks.py:960-985`. The value 0 stops the program in the same way.*
- The own rows stand in the list by rising n. *Caller: `cells/block_leaves.py:177, 234, 245`, `cells/block_zero.py:397-401`.* The stored matrices of `leak` need it, because their key holds the numbers n without their order.
- [Ω_s; V_s] is present if s is own. *`_prepare_modes` (404).* Both factors at 1025 have 3n_S + 3n_V rows, so the lengths agree.

**Concludes.** Outputs: F; for an own mode s also F_s and t_s; entries `tail_rows` and `leak` of the store; the tables `row_W`, `row_O`, `row_Or` and the list of postponed calls are empty afterwards. Nothing is returned.
- *Part without A, or no own row sees s:* nothing is changed.
- *Otherwise* the value grows by

 [if s is own: 2 Re Σ_i u_i\*R_is T_s] − (2/(λ_s α_s)) ‖(1 − P_Q) Σ_i W_is u_i‖² − (1/(λ_v α_s)) ‖(1 − P_{Q−1}) Σ_i O_is u_i‖²,

 where i runs through all own rows that see s. If s is own, t_s gets the groups u_i.

The two factors are exact fractions. All rounding is in the balls. That these squares pay for the parts of ω_s and v_s of higher degree is not concluded here; it is step 8 of the proof in `Audit/Common/CellForm.md`.

**Computes.** The matrices of all seers side by side; their rows of low degree times [Ω_s; V_s] in one product, which is then cut by the row counts and handed to `add_row_pair`; the rows of high degree go to `leak`, once for the W-part and once for the O-part. The key of the product is (key of the mode s, the numbers n of the seers in order).

**Why.** Let 𝐖 be the matrices W_is of all seers side by side, in the order of the list, 𝐎 the same for O_is, and u the column of all u_i. So 𝐖u and 𝐎u are the coefficients of Σ_i W_is u_i and Σ_i O_is u_i.
1. *Return at 1007-1008.* Nothing has been written, and the row tables were empty before (`_drive`, conclusion 4; `rows_against`).
2. *No entry is missing.* At the start both tables are empty. `need` fills `row_W` and `row_O` together, for all pairs (i, s) of the list. `stacked` calls it when its table is empty. So at each reading both tables are full, also if some of the three stored matrices came from the store and were not made here. By the contracts of `need`, `cat`, `masked_rows` and `view`, `stacked` encloses the marked rows of 𝐖 or 𝐎.
3. *Low degrees (1022-1030).* The rows with `low_s_mask` are P_Q𝐖 in the order of the rows of Ω_s, those with `low_v_mask` are P_{Q−1}𝐎 in the order of V_s. So B encloses B° = [P_Q𝐖; P_{Q−1}𝐎]\*[Ω_s; V_s]. The curl ω of T_s has no degree above Q and its velocity v none above Q−1, so the projections may be left out in the product. The basis is orthonormal for the weight r/r̂. With φ_i = ψ_i u_i this gives

   u\*B°T_s = Σ_i ∫_K r [ conj(conj(W_a)×φ_i)·ω + conj(φ_i×conj(O_a))·v ] = Σ_i u_i\*R_is T_s.

   (By formula (2) in step 3 of `Audit/Common/CellForm.md` the bracket is conj(φ_i)·(ω×W_a + O_a×v).) The columns of 𝐖 stand seer by seer, so the piece of B with the next `n_rows[i]` rows encloses R_is, and `add_row_pair` adds 2 Re u_i\*R_is T_s with the part on y_s and enters u_i in t_s. The key at 1023 determines B°: the key of s gives Ω_s and V_s, the n_i give ψ_i, and a = (n_i − s₀, 0), because i and s lie in one block.
4. *High degrees (1031-1034).* The opposite masks mark all other rows, and no degree of 𝐖 or 𝐎 is cut off (`_row_tables`: at most q+d+1 < jr in r, q+d < jz in z). So the two calls of `leak` let the value grow by −(2/(λ_s α_s))‖(1−P_Q)𝐖u‖² and −(1/(λ_v α_s))‖(1−P_{Q−1})𝐎u‖². The factors are quotients of exact fractions; λ_s, λ_v, α_s > 0, so they are finite and > 0. If q+d+2 ≤ Q, then jr = jz = Q+1 and the first matrix has no row; a product with inner length 0 is exactly 0 (`BallBackend.hm`), and the tail is 0 too. The second matrix always has rows.
5. *Bad numbers.* Each step is a contract on enclosures, entry by entry. Where a radius is not finite nothing is claimed, and a report means "refused". 1035 empties the tables. ∎

The factor 2 is paid in step 8 of `Audit/Common/CellForm.md`: ω = Cs, and |Cᵀw|² = 2|w|², since CCᵀ = 2I.

**Used by.** `_drive` (1231, 1243), once for each mode of the list.

**In Lean.** `_CellFormPart4.tail_terms.contract` (`Audit/cells/cell_form.lean`). `_CellFormPart4.tail_terms.tail_inequality` (`cells/CellFormPotentials.lean`) is the completion of the squares for the paying step: for λ_s, λ_v, α_s > 0 and any vectors a, b in the rows of high degree, minus the two losses is at most 2 Re (Σ_i W_is u_i)\*a + 2 Re (Σ_i O_is u_i)\*b + (λ_s α_s/2)|a|² + λ_v α_s|b|², with the sums restricted to those rows.

- *Assumptions and suppliers.* The seers are distinct own modes (line 1006 and `seen_pairs`). The places are good (`_offsets`). q ≤ Q. `W_rows` of each pair and `phi` are enclosed (`_row_tables`, the geometry), and W and O are the matrices that `need.contract` gives for them. `OmV` encloses [Ω_s; V_s] (`_prepare_modes`). Matrices taken from the store enclose the exact ones (`memoized` and `leak`). `short_product_batch`: `arith.MatrixCalls.batch_plain.contract`.
- *Parameters.* Which rows are "low" is free in the theorem: the reader puts in the degrees ≤ Q for W and ≤ Q − 1 for O. λ_s, λ_v and α_s are any rationals in the contract; positivity is used only in `tail_inequality`. The meaning of W and O as functions needs `need.meaning`.
- *Left out, by reading only.* The masks; the keys of `tail_rows` and `leak`; that the target is present exactly if s is own; the choice of the harmonic for each seer; the emptying of the row tables and of `pending_need`. Lean calls `need` before it looks into the store, the program only if a matrix is missing; then the results are not used.

**Open.** Nothing.

## `_CellFormPart4._hold_columns` (lines 1037-1103)

**Assumes.**
- The hold table has a number k, a degree d and arrays b (k × 3 × (d+1) × (d+1)), X and Ξ (k × 9 × (d+1) × (d+1)), given by labels. They are coefficients of polynomials in the basis p_a(r)p_b(z), where p_0, p_1, … are the Legendre polynomials normalised on the sides of K with weight 1. *Sizes: data check `holds/columns.py:43, 76`. It demands that the stored arrays equal new ones, in shape and in every bit; the new ones have these shapes, with one degree for all (`holds/splines.py:390, 424`). Same k in all arrays: test `data/read.py:1006`. d: `cells/leaf_data.py:405`. The meaning of the coefficients belongs to the page of `holds/splines.py`.*
- The entries are complex numbers of 32-bit parts, so the change to 64 bits is exact. *Data check `holds/columns.py:43`; also `checks/clauses.py:752, 897`.* They are finite: *data check `checks/side_conditions.py:197, 600`.* If one were not, its products would claim nothing.
- The labels are own modes with |n| ≤ J. *Caller: `cells/leaf_data.py:406`; test `cells/columns.py:117`.* Data of a label that is no mode of the form would be left out silently.
- γ_j > 0 for each own mode j with X or Ξ. *Test `cells/budgets.py:90` (room > 0) with data check `checks/clauses.py:841-844` (the share for γ is > 0 in all blocks |l| ≤ l_b; demanded at `checks/clauses.py:971`); test `cells/columns.py:115` (holds only in |l| ≤ l_b). For γ = 0 the division stops the program.*
- `triple_table` and `IntervalBasis` enclose the coefficients of r̂ p_a. The size 2d+Q+6 of the matrices is large enough, since the largest degree is d+1. *Contracts on the pages of `cells/field_products.py` and `cells/cell_geometry.py`.*
- S_j encloses the strain of T_j, and `phi` the test functions with degrees ≤ Q. *`_prepare_modes`; `cells/cell_geometry.py:757`.* The lengths at the products are equal: d+1 at 1072, 9n_S at 1087, 3n_S at 1100.
- The first 2k added columns of v belong to the holds. *`_offsets`.*

**Concludes.** Outputs: F; F_j for own j; the places `ix_hold`; the table `hold_rhat`. Nothing is returned. Write the hold columns as (κ, ζ) with k numbers each, κ first, and for a label j

Z_j = Σ_c ( ½ κ_c X_{j,c} + ζ_c Ξ_{j,c} ), where a missing array counts as 0.

The value grows by the sum, over the own modes j that occur in the table, of
- 2 Re ∫_K r ⟨s(T_j), Z_j⟩ − (1/γ_j) ‖(1 − P_Q) r̂ Z_j‖², if j has X or Ξ;
- 2 Re Σ_c κ_c ∫_K r ⟨ψ_j u_j, b_{j,c}⟩, if j has b. (Line 1098 also asks for rows; every mode has them, `cells/leaf_data.py:380`.)

Here s(T_j) is the polynomial strain with the coefficients S_j T_j. No degree of r̂Z_j is lost. The lists t_j are not changed, and need not be, because the elimination always reads the added columns. `hold_rhat` has exactly the labels with X or Ξ; `cells/band_closing.py:90` uses only this.

Without a hold table `hold_rhat` is empty and nothing else happens. This is so in part A (1479-1480). With degree d < Q there is no tail, and line 1096 is not reached. The branch 1049-1050 (no d in the table) is taken by no call.

**Computes.** The table of r̂p_a in Arb at 256 bits, a = 0…d, with max(d+2, Q+1) output degrees; one ball product for each label; then the products S_j\*(·) and ψ_j\*(·) with the degrees ≤ Q, and the Gram matrix of the rest times −1/γ_j. The factor ½ is exact.

**Why.** k and d as above, N = 2d+Q+6, J_r = max(d+2, Q+1) and J_z = max(d+1, Q+1) (1051-1052). The index of the basis b_0, b_1, … in r is called i here.
1. *The table (1053-1058).* Write r̂p_a = Σ_i t_ia b_i. The basis is orthonormal for the weight L = r/r̂, and the multiplication by r̂ is `I` at the axis, `R` otherwise. So `triple_table` with n_in = 1 gives ∫ L r̂ p_a b_i b_0 dr = t_ia·b_0 for i < J_r, a ≤ d. Its assumptions hold: 1+d ≤ N, and J_r ≤ N−1 = 2d+Q+5. b_0 is a constant > 0, equal to its value at r₂, `val_hi[0]`; the division gives t_ia. If the ball of b_0 contained 0, the quotient would not be finite, and `table` refuses it. r̂p_a has degree ≤ d+1 < J_r, so no t_ia ≠ 0 is missing. In Lean it is a hypothesis that the table holds the coefficients after the division by `val_hi[0]`; the supplier `triple_table` has no Lean.
2. *`rhat_coefficients`.* Let g = Σ_ab c_ab p_a(r)p_b(z) be one component of one function. The basis in z is p_0, p_1, … itself, so r̂g has the coefficient Σ_a t_ia c_al at b_i p_l, and 0 for l > d. The program fills up with zeros to J_z degrees in z, writes a as row number, makes one product with inner length d+1, and sorts the result to rows (component, i, l) and one column for each function. These are the numbers above, all of them. The change to 64 bits is exact, and so is the factor ½, since a number with 32 bits is far from the lower end of the doubles.
   So for a label j with X or Ξ the matrix at 1078 encloses X° with X°(κ, ζ) = the coefficients of r̂Z_j.
3. *Low degrees (1085-1092).* The rows with both degrees ≤ Q have the order of the rows of S_j. The nine entries stand in one order in both: place 3a+b is the component a and the direction b (`holds/splines.md`, `cells/cell_geometry.md`; rows (a, b) one after the other). B encloses B° = (P_Q X°)\*S_j. s(T_j) has no degree above Q, so (κ, ζ)\*B°T_j = ∫_K (r/r̂) ⟨r̂Z_j, s(T_j)⟩ = ∫_K r ⟨Z_j, s(T_j)⟩, where ⟨a, b⟩ is linear in b. The columns of B for ξ_j and x_j go to F at (hold, x_j) and their adjoint to (x_j, hold), the adjoint of the y-columns to F_j at the hold columns. By the definition of the value this adds 2 Re of the whole.
4. *High degrees (1093-1097).* The other rows of X° are those of (1−P_Q)r̂Z_j, by 2 without a loss. The value grows by −(1/γ_j) times the Gram matrix, with an exact fraction. There is no such row exactly if d+1 ≤ Q. Then r̂Z_j has no degree above Q, the square is 0, and 1095 leaves it out.
5. *b (1098-1103).* B encloses ψ_j\*P_Q(r̂b_{j,c}), c = 1…k. ψ_j has degrees ≤ q ≤ Q, so u_j\*B°κ = Σ_c κ_c ∫_K r ⟨ψ_j u_j, b_{j,c}⟩. B and its adjoint go to F at the first k added columns: 2 Re of it.
6. *The rest.* 1081-1082 leave out all modes that are not own. The places are right and different ("Lists of places" at the end of this page). An entry that is not finite makes the products with it claim nothing, or a report is set. ∎

**Used by.** `assemble` (1258).

**In Lean.** `_CellFormPart4._hold_columns.contract` (`Audit/cells/cell_form.lean`) and `_CellFormPart4._hold_columns.value_as_integrals` (`cells/CellFormPotentials.lean`). The definition is one own mode. Its inputs are the table, the data (already halved and joined, zeros where X or Ξ is missing), S_j, `phi` and γ.

- *Assumptions and suppliers.* The Arb table contains some numbers t (`triple_table`); that they are the expansion of r̂p_a is not supplied in Lean. S_j and `phi` are enclosed (`_prepare_modes`, the geometry). The places of the mode are good and the hold places distinct (`_offsets`). Q+1 ≤ J_r and Q+1 ≤ J_z. The loss has the sign of the page only for γ_j > 0 (`cells/budgets.py:90`, `checks/clauses.py:841-844`).
- *The calls of `arith/`.* As in the program, lines 1089-1103 call `add_into`, with the property of `BallBackend.add_into.contract` (`Audit/arith/backends.lean`); `mm`, `hm` and `scale` are any results with the properties of their pages.
- *The integrals.* `value_as_integrals` gives the integrals of the X and Ξ part only. It assumes: orthonormal bases, with continuous basis functions; a continuous weight L with L r̂ = r; r̂p_a expanded in J_r degrees of the basis (this needs d+2 ≤ J_r); d+1 ≤ J_z; halved data. With J_z < d+1 coefficients would be dropped; the contract does not exclude this, lines 1051-1052 do.
- *Left out, by reading only.* The loop over modes and labels and the sum over them; the early return; the degrees d, J_r, J_z; `hold_rhat` and `ix_hold`; the test `has_rows`.

**Open.** Nothing.

## `_CellFormPart4._band_tables` (lines 1105-1113)

**Assumes.**
- `lg_tables(a, x)` returns as its second matrix the enclosure `full` described in its section, for x = 1 and x = 0. *Contract of `lg_tables` (263-275).*
- The list of low places is set. *`_field_tables` (284), called before (1252).*

**Concludes.** Three fields are set; nothing is returned.
- `LG_r`: asked for the harmonic a, it gives an enclosure of `full` with x = 1, that is with weight r².
- `LG_v`: the same with x = 0, weight r.
- `curl_T`: the matrix Cᵀ, exactly (entries 0, ±1; radius 0).

The first two are made when they are asked for. They are not kept in the table itself. With a store `memoized` keeps them under the name and a; without a store each request makes them again, with an equal exact matrix.

**Computes.** Nothing at the time of the call, except the copy of Cᵀ.

**Why.** Read off.

**Used by.** `assemble` (1259). The tables are read at `cells/band_closing.py:96, 127, 145`.

**Open.** Nothing.

## `_CellFormPart4.row_terms` (lines 1115-1180)

**Assumes.** i is a mode of the list that has rows; g its geometry; md its numbers.
- The function is called once for each such i, after all tables are made. *Caller `_drive` (1234); order in `assemble`.*
- `own` of the mode encloses G_i: (y0 + z₁yZ)P + iω yV P in part AB, the first term in part A, the second in part B. *Contract of `_own_terms`.*
- τ_i > 0 and finite, υ_i finite. *τ: test `assembly/index_checks.py:1078`. An infinite number stops at the fraction (`arith/balls.py:101`).* The sign of υ is not needed here.
- M_ig as a ball matrix has radius 0, is exactly Hermitian where finite, and has as many rows as i has test functions. *Contract of `closing_inverse`.*
- `closing_factor` returns L and ε < 10⁻⁶ with z\*M⁻¹z ≤ |Lz|²/(1−ε), or refuses. *Its contract; in the leaf of the source M is tested to be positive definite there.*
- The leaf of block g uses the same matrix M_ig when it subtracts z\*M_ig⁻¹z. *Only 64-bit keys of the matrices are compared (`assembly/index_checks.py:1127-1144`). That equal keys mean equal matrices is taken for granted: `Audit/Common/Assumptions.md`, section 8, N27.* If a mode j of the pair has a port matrix, both leaves must also use the same K₀ for j, because w_j η is written in the unknowns after the shift by K₀. *Here, too, only keys are compared (`assembly/index_checks.py:1101-1102`). That a leaf with ports uses no extra inner degrees is tested at `assembly/index_checks.py:1092`.*
- The inner lengths of all products agree; a long product does not test this. *R_ij or [Ω_j; V_j] times w_j (1159, 1172): w_j is filled up to the length of T_j (1382-1384, contract of `PaddedPortData.__getitem__`). Products with M, L and ρ_i have as inner length the number of rows of i, at most 91 (`checks/side_conditions.py:462`), so they take the short way, which tests it (`arith/balls.py:1082`).*
- "Near" gives the same answer in both leaves of a pair. *`ports_reach`.*
- No port acts on a band mode. *Data check `checks/mode_rule.py:65`.* So the branches with `port_band` at 1135 and 1139 are never taken.
- Nobody needs the entries of `row_W`, `row_O`, `row_Or` when `rows_against` empties them. *`tail_terms` and `band_terms` run at other times (1241-1244) and make them anew.*
- Ports occur only together with groups. *Page `cells/leaf_data.md`, `_mode`, "Ports without a shift stop the run"; with a shift there are groups (`cells/leaf_data.py:95`).*
- The places of the port columns of one block in v are different from each other, from the rows of the multipliers and from the places of all (ξ, x); the places of the multipliers u and of all (ξ, x) are different. *`port_matrices` (`cells/columns.md`), conclusions 2 and 3; `_offsets`, conclusions 1 and 4.*

**Concludes.** Outputs: F; F_j, t_j, H_j of own modes; `seen_pairs`; entries of the store of closing matrices, and in part B of the store of products; `info['closing_values']` through `closing_inverse`; `test_phi`. The tables `row_W`, `row_O`, `row_Or` are empty after each use. Nothing is returned.

*Case 1: i is own.* Let g run through the other blocks that contain a mode of the list seen by i. The value grows by
1. 2 Re u_i\*G_i T_i (all parts);
2. −(1/τ_i + υ_i) u_i\*Γ_i u_i − Σ_g u_i\*M_ig u_i (parts B and AB);
3. in part AB, 2 Re Σ_j u_i\*R_ij w_j η over the modes j of other blocks that i sees, that have a port matrix and are near; and, if i has ρ_i, 2 Re Σ_g u_i\*M_ig ρ_i η over the near blocks g. In part B `_row_terms_part_B` adds these.

All pairs (i, s) with s = (label of i) − a, a a harmonic, are registered, also those with band modes.

*Case 2: i is in another block and sees an own mode.* In part A nothing happens. In part AB the value falls by at least z\*M_il⁻¹z, where

z = Σ_j R_ij T_j − [ Σ_j R_ij w_j + M_il ρ_i ] η, with j over the own modes seen by i;

the bracket is there only if the block of i and l are near, and only with those of its terms for which w_j or ρ_i exists. In part B `_row_terms_part_B` puts the same vector on the waiting list.

*Case 3: i is in another block and sees no own mode.* Nothing happens.

The part between two own modes, 2 Re u_i\*R_ij T_j, is not added here; `tail_terms` does it.

**Computes.** Item 2 adds exact multiples of ball matrices. (Γ_i comes directly from a ball product, `cells/cell_geometry.py:798`, so its low words are small enough for a general factor in `accumulate`.) Case 2: L, ε from `closing_factor`; the matrices L·R_ij and the port columns with sign −1, terms on common columns joined by `merge_columns`; then `subtract_square` with f = 1/(1−ε), an exact fraction. Port products of several modes are added before the call, which is right because all modes of a block use the same port columns (1406-1412). The matrices R_ij have a key at 1156, but nothing is kept: this line is reached only in part AB, and then there is no store (1334).

**Why.** The labels t_a = (label of i) − a are different for different a. So each mode j seen by i belongs to one a, and no pair (i, j) comes twice. `sources` holds the blocks of the listed modes among the t_a, without the block of i; without groups there is one block, and `sources` is empty. The selection of the targets (lines 1121-1156, 1190-1194) is argued here by reading and is not in Lean.
- *Case 1, items 1 and 2 (1126-1133).* Item 1: `add_row_pair` with the matrix `own`, by the contract of `_own_terms`. Item 2, only if part B is made: `accumulate` on the full square of the places of u_i, with the exact fraction −(1/τ_i + υ_i) and the Gram matrix Γ_i, then with −1 and M_ig for each g in `sources`. Γ_i is Hermitian. M_ig is the matrix X of `closing_inverse`, conclusion 2, which is exactly Hermitian whatever the stored numbers are. So F° stays Hermitian.
- *Nothing to do (1134-1136).* i is not own. In part A the function returns. Otherwise, since `port_band` = 0, it returns exactly if the own block is not in `sources`, that is if i sees no own mode: case 3.
- *`seen` (1137-1141).* For own i: all a. Otherwise: the a for which t_a is an own mode; there is one, since the own block is in `sources`. If the cell has no harmonic at all, `sources` and `seen` are empty, and an own i returns at 1141 with items 1 and 2 done; nothing else is due.
- *Part B (1142-1145):* the contract of `_row_terms_part_B`. The entries and `closing` are as assumed there.
- *Part AB, i own.* All pairs are registered (1149). Targets outside the list and own modes are passed over (1150-1154). For a mode j of another block with a port matrix and near, `rows_against` with [Ω_j; V_j]w_j encloses R_ij w_j. X at (u_i, η) and X\* at (η, u_i) add 2 Re u_i\*R_ij w_j η. 1162-1166 add 2 Re u_i\*M_ig ρ_i η in the same way for the near g. This is item 3. In part A there are no ports, so nothing of this happens.
- *Part AB, i not own (case 2).* `cross[j]` encloses R_ij for each own j seen by i. With M = M_il, `closing_factor` refuses, or gives an exact matrix L and 0 ≤ ε < 10⁻⁶ with z\*M⁻¹z ≤ |Lz|²/(1−ε); then M is finite and positive definite. If the blocks are near, the port terms are Σ_j R_ij w_j (one list of places, since all these j lie in block l) and M ρ_i; `merge_columns` keeps their sum. With the factor −1, which is exact, the input of `subtract_square` stands for Z = Σ_j L R_ij T_j − L[ Σ_j R_ij w_j + M ρ_i ]η = Lz. Its assumptions hold: all matrices have the rows of L; J holds different own modes, whose H_j were set at 585; the other places are port columns; f = 1/(1−ε) is an exact fraction > 0. So for all y and v the value falls by at least |Lz|²/(1−ε) ≥ z\*M⁻¹z.

All products are ball products, so every statement holds for all exact matrices in the balls; a report means "refused". ∎

*Why the two cases belong together* (step 8 of the proof in `Audit/Common/CellForm.md`): for M > 0, 2 Re u\*z ≥ −u\*Mu − z\*M⁻¹z. The leaf of the row pays the first term, the leaf of the source the second.

*One leaf, one label, two uses.* `info['closing_values']` is a table by label, and a second entry replaces the first without a comparison (`cells/band_closing.py:332, 339`). A leaf does use a label twice: in block l ≥ 1 if 2l is a shift (the own row (n, l) with source −l, and the row (−n, −l) with source l), and in block 0 for each shift d > 0 (the own rows (n, 0) with source d and (−n, 0) with source −d; the rows (n, d) and (−n, −d) with source 0). This does no harm: both uses have the same matrix, bit for bit, one of them conjugated. *Contract of `closing_inverse`, conclusion 5 (page `cells/band_closing.md`); it rests on `CellBlock.mode`, "Mirror image" (page `cells/leaf_data.md`).* No test sees it. So the one digest that is kept speaks for both uses, and between two leaves only this is taken for granted: equal digests of 64 bits mean equal matrices.

**Used by.** `_drive` (1234).

**In Lean.** `_CellFormPart4.row_terms.contract` (`Audit/cells/cell_form.lean`; the inputs are structures of `cells/CellFormRows.lean`). It has one part for an own row and one for a row of another block that sees an own mode. The inputs are `row_W`, `row_O`, `OmV`, w, ρ_i, `own`, Γ_i and the closing matrices, each as balls that enclose exact matrices.

- *Assumptions and suppliers.* The places are distinct (`_offsets`). The port columns of each list are distinct (`port_matrices`, `_offsets`). For an own row, F and H stay Hermitian if Γ_i and the M_ig are Hermitian (the geometry; `closing_inverse`, conclusion 2). For a row of another block: the port columns are apart from the places of all (ξ, x); the own modes `js` are distinct (labels) and there is at least one; M is Hermitian where finite (`closing_inverse`); at most 2^20 rows (here at most 91, `checks/side_conditions.py:462`). The calls into `arith/` are those of `CellCalls`; as in the program, lines 1160-1166 call `add_into`, with the property of `BallBackend.add_into.contract` (`Audit/arith/backends.lean`). `closing_factor` is the definition of `band_closing.lean`, and takes the assumption on the tables of moduli.
- *Not composed.* That `row_W` and `row_O` are the outputs of `need` is not in any theorem here. So the product (low rows)\*`OmV` of the theorem is R_ij only by hand.
- *Runs without report.* Shown only for arbitrary results of the calls; for a row of another block only if `closing_factor` runs without report with finite ε and there are at most 2^40 modes. An example in Lean has ports and meets the assumptions.
- *Left out, by reading only.* The selection of targets and of sources; `ports_reach`; which modes go into the two lists (1121-1158); the flags of the parts; `seen_pairs`; the key at 1156; `info`; the emptying of the row tables; that all modes of a block use the same port columns (1406-1412). The common port places are taken in any order, not in that of `np.unique` (line 147), and the port products are added one after the other; neither changes what is claimed.

**Open.**
- **[glue]** The two halves need the same M, or M in the leaf of the row ≥ M in the leaf of the source. From equal keys of 64 bits this does not follow. Smallest example, 1×1: M = 1 in the leaf of the row, 4 in the leaf of the source, u = 1, z = −1; the coupling is −2, but only 1 + 1/4 is paid. `cell_form` and all sums of leaves rely on it. For pairs of matrices from two leaves every needed pair is compared, by reading, so there only two different matrices with the same key could do harm (see `equality_keys_of_matrices`). The same holds for K₀ of the modes with ports.

## `_CellFormPart4._row_terms_part_B` (lines 1182-1218)

**Assumes.** As for `row_terms`, and
- `entries` lists (harmonic a, target t, number of the mode t or none) for all targets of i if i is own, and otherwise for the own targets. `closing` holds the matrices M_ig if i is own, and is empty otherwise. *Caller: 1137-1144, the only one.*
- All modes of one block use the same port columns, and block number = l. *1406-1420 with the test 1518-1520.*
- `closing_factor_lazy` returns L, ε such that z\*M⁻¹z ≤ |Lz|²/(1−ε) if ε is finite and < 1. **It tests nothing.** *The test comes later: `close_sources` refuses unless all ε < 10⁻⁶ (`cells/band_closing.py:487, 493-496`), and `_drive` hands every entry to it.*
- `ports_times(A, js, n)` encloses A·(the port matrices of js, one below the other). *Contract on the page of `cells/band_closing.py`.*

**Concludes.** Outputs: F; `seen_pairs`; `pending_sources`; entries `rows_block` of the store; closing matrices and their keys as in `row_terms`. Nothing is returned.
- *i own.* The value grows by item 3 of `row_terms`. The columns η on y do not arise, so F_j and t_j stay.
- *i of another block.* The value does not change. One entry (list of own modes js, L·R, port terms, ε) is put on the waiting list of the block of i. It stands for the vector L z, with z as in case 2 of `row_terms`: L·R acts on the T_j, j in js, one after the other, and the port terms have the factor −1. The entry has at least one mode and one row.
- The pairs (i, t) of the given entries are registered.

**Computes.** R = the matrices R_ij side by side, in the order of the entries, kept under (n of i, and harmonic and key of j for each entry). The first factor of the port part is multiplied by L before the port matrices are; this is only another order of an exact product. The sum of the near M_ig is formed in balls before it is multiplied by ρ_i.

**Why.** L(Σ_j R_ij T_j − Σ_j R_ij w_j η − Mρ_i η) = Σ (L R_ij)T_j − (L R w)η − (L M ρ_i)η.

**Used by.** `row_terms` (1143).

**In Lean.** `_CellFormPart4._row_terms_part_B.contract` (`Audit/cells/cell_form.lean`), with one definition for an own row and one for a row of another block. The row tables, `OmV`, w, ρ_i and the closing matrices are inputs.

- *Assumptions and suppliers.* The inputs are enclosed, the places distinct (`_offsets`), the port columns distinct (`port_matrices`). For a row of another block: at least one mode; M as `closing_inverse` gives it; at most 2^20 rows (as in `row_terms`). `closing_factor_lazy` and `ports_times` are any results with the properties of the page of `cells/band_closing`.
- *Not in this theorem.* The test of ε: it gives the bound only if ε is finite and < 1, and `close_sources` must make the test (`cells/band_closing.py:487, 493-496`). That `row_W` and `row_O` come from `need` is not composed in Lean.
- *Left out, by reading only.* The selection of the entries (1188-1196); the grouping by source block; the store `rows_block` and its key; `seen_pairs`; the list `pending_sources` by block; the change from port numbers to places in v (the theorem has places; `close_sources` adds the offset, `cells/band_closing.py:499`).

**Open.**
- **[glue]** The same M, and for ports the same K₀, in both leaves, as in `row_terms`.

## `_CellFormPart4._drive` (lines 1220-1245)

*The list calls this exact. Other pages rely on its order of calls, so it is written like a contract.*

**Assumes.**
- `row_terms`, `tail_terms`, `band_terms`, `close_sources` do what their contracts say. *Their sections.*
- The labels of the modes are distinct, and no band mode is a mode. *`CellForm.__init__`.*

**Concludes.** Outputs: the fields that the called functions change, and the waiting list `pending_sources`, which is empty at the end. If the function returns:
1. `row_terms` was called exactly once for each mode with rows, in the order of the list.
2. `tail_terms` was called exactly once for each mode, `band_terms` exactly once for each band mode. At that time all rows that see this mode were done. So all own rows that see it were registered (1149, 1188), and no later row sees it.
3. Every entry of the waiting list was given to `close_sources` exactly once, and so its ε was tested. *Test: 1245.*
4. The row tables are empty after each `tail_terms` and `band_terms` (1244).

A mode or band mode that no row sees gets the number −1 and is done before the first row; then it finds no row, and nothing is added for rows. All modes of the cells have rows (`cells/leaf_data.py:380`), and with a harmonic a the list has −a, so each band mode that touches an own mode is seen by the row of that mode.

**Computes.** For each label s the number of the last mode whose rows see s. Then one pass over the numbers −1, 0, 1, …: the row of the mode, then perhaps the waiting list, then the tails and band modes whose last row this was. The waiting list is emptied when (its rows)·(length of v) passes 4.5·10⁷, or 3·10⁷ if the next mode lies in another block, and in any case after the last mode. These two numbers only limit memory. Where the list is cut changes only the common factor 1/(1−ε), with ε the largest one of the piece (`cells/band_closing.py:487, 497`), and the rounding. For every cut the value falls by at least Σ |Lz|²/(1−ε of the entry). An empty list of modes does not occur; the own block has 2J+1 modes, or one.

**Why.** The number of the last row is the largest i with s = (label of i) − a for a harmonic a, because the loop at 1226-1229 goes upwards and overwrites.

**Used by.** `assemble` (1260).

**Open.** Nothing.

## `_CellFormPart4.assemble` (lines 1247-1265)

**Assumes.**
- The form object is new. *Callers: 1480 and 1525 call it directly after the constructor.*
- The contracts of all functions called at 1250-1260.
- The assumptions of `cell_form` on the arguments.

**Concludes.** Return value: that of `_finish_form` (`cells/elimination.py:560-609`), see `cell_form`. The object cannot be used again: many of its fields are emptied (1261-1264, and in `_finish_form`). Before the call at 1265 the following holds.
1. F, F_j, H_j enclose matrices F°, F_j°, H_j° with F° and H_j° Hermitian. Only the lower triangle of F has this meaning (after `_load_snapshot` and `close_sources`). For no pair j ≠ k is there a term between y_j and y_k.
2. F_j° is exactly 0 outside the groups named in t_j and the added columns. *Each function that writes into F_j says so in its section: `add_pair`, `add_row_pair`, `add_col`, `subtract_square`, `_own_and_cross_potentials`, `_hold_columns`, `_load_snapshot`, `close_sources`; `band_terms` writes nothing there.*
3. In part A no H_j is set, and there are no added columns.
4. In parts AB and B: for all y and v the value is at most 𝓔_l(y, v), the sum of the ten amounts below, formed with the numbers and shares that the caller gave for this block.

| | amount | made in |
|---|---|---|
| 1 | energy, own potentials, their corrections, own ports: items 1 and 4 of `_own_and_cross_potentials` | 548-561, 574-578 (B); 585-593, 643-647 (AB) |
| 2 | coupling of two own modes: item 2 there | 596-640 (A, AB) |
| 3 | coupling to the port matrices of near blocks: item 3 there | 566-573 with 649-690 (B); 605-616 (AB) |
| 4 | minus the tails of the potentials: the table in `_xk_diagonal`, and `xk_constant` | 839-851 (A, AB); 562 (B), 853 (AB) |
| 5 | own rows: 2 Re u_i\*G_iT_i − (1/τ_i+υ_i)u_i\*Γ_iu_i − Σ_g u_i\*M_igu_i | 1127 (A, B, AB); 1129-1133 (B, AB) |
| 6 | rows against own modes, 2 Re u_i\*R_ijT_j, and minus the tails of the rows: `tail_terms` | 1022-1034 (A, AB) |
| 7 | rows against near ports: item 3 of `row_terms` | 1158-1166 (AB); 1199-1201, 1215-1218 (B) |
| 8 | −Σ_i z_i\*M_il⁻¹z_i, i over the rows of other blocks that see an own mode, z_i as in `row_terms` | 1167-1180 (AB); 1203-1214 with `cells/band_closing.py:433-530` (B) |
| 9 | minus the squares for the band modes: `band_terms` | `cells/band_closing.py:73-197` (A, AB) |
| 10 | hold columns: `_hold_columns` | 1084-1103 (B, AB) |

The value can differ from 𝓔_l only by: the factors 1/(1−ε) and the split of the y-parts in 8; the factors in 4, which are rounded up (in a run that ended with PASS, see `_xk_diagonal`); and, if a common part A is loaded, smaller numbers and additional sources in 4, 6 and 9. Each of these only subtracts more.

5. *Uncoupled cells.* Suppose that all harmonics of the cell are (0, d). Then F° has no entry between unknowns or rows of two different own modes. Two own modes meet in F° only through the added columns. By the call at `cells/block_leaves.py:330` the kind "uncoupled" is asked for only in such a cell (`cells/leaf_data.py:79`), and `FrequencyForm.__init__` (page `cells/elimination.md`) needs this.

Part A and part B together give the same ten amounts as part AB. Both parts use the same K₀ for a mode, so y means the same in both (`K0_for`, conclusion (c)).

If a test fails anywhere, the call returns nothing. The object is local to the call and is dropped. What stays in the stores is described at `memoized`.

**Computes.** The order of the steps: load part A (only part B); test of the blocks; tables of the fields; modes; potentials; far ports; tails of the potentials; row tables; holds; band tables; rows, tails, band modes and closings. Each step only adds to F, F_j, H_j. H_j is set in the potentials, before `subtract_square` and `close_sources` read it.

**Why.** The constructor gives the value 0 (`CellForm.__init__`, conclusion 1). After that only the functions of the table change F, F_j, H_j or t_j; `check_group_layout`, `_field_tables`, `_prepare_modes`, `_row_tables` and `_band_tables` (1251-1253, 1257, 1259) do not. All writing is by `accumulate`, `add_into`, `evaluate` or a copy, entry by entry. So "the value grows by D" may be used with the lower triangle of F alone, once only this triangle is right. The amounts of the called functions add up.

*The ten amounts, in the order of the steps.*
- *1250, part B:* `_load_snapshot`. The inner form is made by this same function with part "A". For part A line 1250 does nothing, so what is shown below for part A may be used here without a circle. By conclusions 1 and 2 of `_load_snapshot` the value is then at most that of part A.
- *1254:* items 1, 2, 4 of `_own_and_cross_potentials` are the amounts 1 and 2, item 3 is amount 3 in part AB, item 5 is `xk_constant`. *1255:* `_cross_port_columns` is amount 3 in part B.
- *1256:* `_xk_diagonal` subtracts at least the sum over the harmonics in amount 4, since its factors are not below the exact ones; in part AB it also calls `xk_constant`.
- *1258:* `_hold_columns` is amount 10.
- *1260:* by conclusions 1 to 3 of `_drive`, `row_terms` is called once for each mode with rows, `tail_terms` once for each mode, `band_terms` once for each band mode, and each waiting entry goes once to `close_sources`. `row_terms`, case 1, gives the amounts 5 and 7, in part B with `_row_terms_part_B` for 7. `tail_terms` gives 6; all own rows that see s are registered then. `band_terms` gives 9; a band mode with share 0 has neither an own source nor an own row (tested there) and gives 0 on both sides.
- *Amount 8.* Each row i of another block that sees an own mode comes once. In part AB the value falls by at least z_i\*M_il⁻¹z_i (`row_terms`, case 2). In part B the entry stands for L z_i, and the value falls by at least the sum of |L z_i|²/(1−ε_i), with all ε_i < 10⁻⁶ (`close_sources`, conclusions 1 and 5). By `closing_factor_lazy`, conclusion 2, this is at least the sum of z_i\*M_il⁻¹z_i.

*Each amount is there once.* Part AB makes all of them. Part A makes 2, the sum over the harmonics in 4, the first term of G_i in 5, 6 and 9. Part B makes 1, 3, `xk_constant`, the second term iω yV P of G_i and the two other terms of 5, 7, 8 and 10. This is the last column of the table, and the sections of the called functions say so for each part. Each inequality above goes in the same direction, so the value is at most 𝓔_l. This proves 4.

*Conclusion 1.* The enclosures are those of the called functions. Each exact matrix added to F is Hermitian: it comes with its adjoint at the mirrored place; or it is a real multiple of a Gram matrix, of P\*EP with E Hermitian, or of w\*Mw with M Hermitian; or it is M_ig. H_j is a sum of Hermitian matrices: the y-block of P\*(…)P, the Gram matrices N_ω, N_s, N_v, the y-block of `yg`, and Gram matrices with positive weights. A term between y_j and y_k would need a place, and there is none; that such terms are not lost by mistake is part of the conclusions of `add_pair` (it leaves them out and says so), `subtract_square` and `close_sources` (they pay for them).

*Conclusion 2.* In the listed sections each function that writes into F_j names in t_j the groups of the columns where its exact matrix is not 0, or writes to added columns only. `add_col` and `_hold_columns` write to added columns only. A sum of matrices that are 0 at a place is 0 there.

*Conclusion 3.* The inner form gets neither holds nor ports (1479-1480). `Hyy` starts as "None" (1330). It is written at 555 (part B), 585 and 592 (not in part A), 254 (only from 1178, part AB, since `band_terms` calls with `skip_y`) and `cells/band_closing.py:529` (part B, since only `_row_terms_part_B` fills the waiting list).

*Conclusion 5.* The own modes have one l and different n. A row or mode i is joined to a mode j only if (label of i) − (label of j) is a harmonic (0, d), so only if both have the same n. Hence an own mode is joined to no other own mode, and a row of any block sees at most one own mode. Here are all lines that write into F, with the places where the exact matrix can differ from 0:
- 187-188 (`add_pair`): one mode at 585, 588, 593. At 639 the two modes are joined, so they are the same.
- 204-205 (`add_row_pair`): one mode at 1127. At 1029 the own row i sees the own mode s, so i = s.
- 487, 489, 557, 561, 590, 851, 1130, 1133: the places of one mode or of its rows.
- 994 (`leak`), called from `tail_terms`: the own rows that see s have the n of s, so there is one. Line 998, the same without a key, is reached by no call (section `leak`).
- 233, 235 (`subtract_square`): at 1178 the list J has one mode, and the other places are port columns. The other call, `cells/band_closing.py:191`, and `leak` at 194 there are for band modes. There are none: `band_of` returns an empty list for such a cell (page `cells/leaf_data.md`).
- `cells/band_closing.py:503` (`close_sources`) subtracts f·C\*C. Each row of C belongs to one row i of another block and is exactly 0 outside the one own mode seen by i and the port columns. So in each product conj(C_rp)·C_rq with p, q in two own modes one factor is 0, and the entry of C\*C is 0.
- 166-167 from 213, 689, 1200, 1217, and 578, 615, 616, 646, 1089-1103, 1160-1166: at least one of the two places is an added column.
- `cells/band_closing.py:268, 270`: not reached, since they need ports on the band (page there, `_band_port_terms`).
- 1505-1508: the copy of a part A. It was made by the lines above. A common part A has own modes of one block with different n, the harmonics of this cell and no band modes (`cells/block_leaves.md`, `common_part`), so the same reasons hold.

These are statements about the exact matrices. The stored balls at such places only enclose 0. ∎

No test sees a failure of 5. The test at `cells/elimination.py:402` looks only at the lists t_j. `leak` writes into F on the rows and makes no entry in them; `subtract_square` can leave the entry out too, but only for band modes (`cells/band_closing.py:191`).

**Used by.** `cell_form` (1525); `_load_snapshot` (1480) for the inner part A.

**Open.** Nothing of its own. It passes on what `row_terms` takes for granted.

## `CellForm.__init__` (lines 1277-1340)

**Assumes.**
- The box consists of doubles, 0 ≤ r₁ < r₂, z₁ < z₂. *Data check `data/read.py:841-844`, `cells/skeleton.py:28-30`; the exact height is tested in `geometry`.*
- The labels (n, l) in `modes` are distinct. *Callers: `cells/block_leaves.py:245` and `cells/block_zero.py:400-401` take each n once for each of the distinct blocks of `cells/leaf_data.py:93`, then modes of blocks that are not among these (`cells/leaf_data.py:104-105`). Inner part A: a part of the same list (1458), or `cells/block_leaves.py:163, 178`, where the labels are keys of a dictionary.*
- No label in `band` is a label in `modes`, and none occurs twice. *Callers: `cells/leaf_data.py:395-398`, made from a set, without the n with |n| ≤ J near the block; for the common part the test `cells/block_leaves.py:176`.*
- The list of fields is not empty, and all fields of a cell have one degree d. *Data check `check_modelDegrees`, `checks/data_conditions.py:1774-1780`.* Only the table W of the first harmonic is read for d (1296).
- `geometry` in floating point gives the same sizes n_y, n_ξ, n_x and number of test functions as in balls. *Contract of `geometry`, conclusion 1; both calls have the same arguments (1307, 377).*
- `groups['share']` gives exact fractions ≥ 0. *Caller: `cells/leaf_data.py:203-207`; minima at `cells/block_leaves.py:147-149, 169-173`.*
- No strip F_j of an earlier form is needed any more. *Callers: 1478 drops those of the outer form before the inner one is made, and 1481-1483 copy those of the inner form before 1485. `cell_form` is called for one form after the other, and its result holds no strips (`cells/elimination.py:167, 358`).*
- If the options contain a store, it was made for this cell, one set of field coefficients and one number `xi_volume`. *Caller: `cells/block_leaves.py:278`, one store for each run; see `memoized`.*

**Concludes.** Outputs: the fields of the object; the global table `MULT_CACHE` (if its entry is new, the oldest ones are dropped first, so that at most 8 stay); the global table of geometries (`cells/cell_geometry.py:199-207`); the entry `cell` of the store. For a large form the F_j lie in one global block of host memory, which `zero_strips` clears and gives out again (`cells/elimination.py:100-108`). So the strips F_j of an earlier form can be overwritten when a new form is made. If the constructor returns:
1. *The start.* F and all F_j are 0 with radius 0, no H_j is set, all t_j are empty. So the value is 0. F_j exists exactly for the own modes.
2. `index_of` gives for each label the number of its mode. `is_own` marks the modes of the own block; without groups every mode is own, and the own group has the number 0.
3. d, q, Q, Q+1, n_S = (Q+1)², n_V = Q², the list of harmonics; r_low = r₁, or 1 if r₁ = 0.
4. `mult` is a `FieldMultiplier` for r₁, r₂, the height, d, Q and this rule of products. Its tables depend on nothing else.
5. *Shares.* For each mode and band mode the shares over the blocks present in the list add up to at most 1. *Test: 1321-1322, in fractions.* The second half of this test always passes, because the groups have the entry `total_share` (`cells/leaf_data.py:217`).
6. *Part.* "A" if asked for; otherwise "B" with a store and "AB" without one. An empty store counts as a store. So runs with one block l ≥ 1 take AB (`cells/block_leaves.py:278`); runs with several blocks, and block 0 always, take B.
7. *Store.* Its entry `cell` equals (box, m, q, Q, kind of arithmetic, list of harmonics, d) of this form. *Test: 1339.* The field coefficients and `xi_volume` are not in it.
8. Layout: `_offsets`. Ports: see `_ports_setup` in the table at the end; `port_dp` and `port_band` are 0 without ports.

If 1313, 1322 or 1339 fails, or a test in `geometry` or `zero_strips`, there is no form. An entry of `MULT_CACHE` made before is complete and stays.

**Computes.** Copies of the arguments, sizes, sums of fractions. No rounding.

**Why.** Read off. For 4: the tables of `FieldMultiplier` are made from exactly these numbers (`cells/field_products.py:33-46`).

**Used by.** `cell_form` (1525), `_load_snapshot` (1479).

**Open.** Nothing.

## `CellForm._offsets` (lines 1361-1375)

*The list calls this exact. The elimination and the callers of `cell_form` rely on the order, so it is written like a contract.*

**Assumes.** The sizes n_ξ, n_x and the number of rows of each mode are those of the ball geometry. *`CellForm.__init__`.* The numbers k of holds and p of ports are those of the tables given. *`cells/leaf_data.py:409`, `cells/columns.py:308`.*

**Concludes.** Fields set; nothing is returned.
1. The vector v has this order: ξ of all own modes in the order of the list; x of all own modes; 2k hold columns (none without a hold table); p port columns; u of all own modes that have rows.
2. `n_cols` = 2k + p. `n_x` = the length without the multipliers, so the added columns are the last `n_cols` places before `n_x`, and the ports are the last p of these. `n_all` = the full length.
3. `off_xi`, `off_x`, `off_rows` are the starts of the parts, each with one more entry for the end. The last entry of `off_xi` is the number of all ξ; the last entry of `off_x` is the number of all ξ and x.
4. For an own mode j: `ix_x[j]` = the places of ξ_j, then those of x_j, increasing; `ix_rows[j]` = the places of u_j, increasing and all ≥ `n_x`. The lists of different own modes, and the added columns, do not overlap.
5. `n_rows[i]` = the number of test functions if the mode has rows, else 0, for every mode, own or not.

**For a mode that is not own, `ix_x` and `ix_rows` name places of other modes.** They must not be used, and no test looks for this. *Callers, all places that read the two lists:* 186-207, 226, 487-489, 557-561, 578, 590, 851, 988, 1080-1103, 1126-1133, 1160-1166, 1200, 1217 and `cells/band_closing.py:163, 471` are reached only with own modes; `cells/elimination.py:350, 404, 411-412` run over the own modes, and :578 over lists t_j, which name only own modes.

**Computes.** Sums of whole numbers in 64 bits.

**Why.** Modes that are not own count with length 0 in the sums, so the starts of the own modes follow each other without gap.

**Used by.** `CellForm.__init__` (1326). The order is used in `cells/elimination.py:131-134, 338-419`, `cells/band_closing.py:441-447`, `cells/block_zero.py:406-407`, `cells/block_leaves.py:364`, and in `_load_snapshot`.

**Open.** Nothing.

## `CellForm.ports_reach` (lines 1400-1404)

Exact: whether the port columns of a pair of blocks l₁, l₂ enter their coupling. With D = |l₁ − l₂| the answer is yes if D ≤ `dp`, or if D ≤ `dp3` and max(|l₁|, |l₂|) ≤ `lp3`. The function is symmetric in l₁ and l₂. Without ports the answer is yes only for D = 0; this has no effect, because then no w_j and no ρ_i exists. *Assumption:* the three numbers are those of the options. *Caller: `cells/columns.py:308-309` hands them on, so the missing-value defaults at 1389 and 1403-1404 are not used.* Callers use two things. (1) The leaf of the row and the leaf of the source give the same answer for a pair; otherwise a port term would be paid in one leaf and missing in the other. Within a run both read the same options. *Between runs: tests `assembly/index_checks.py:756-760` (equal numbers in all runs with ports, up to `far_rule_ok`, :137-140) and `assembly/index_checks.py:992-995` (the leaf used them); data check `checks/mode_rule.py:70-71`.* (2) It is the same rule as `ports_near` (`cells/leaf_setup.py:252-256`), which decides in `cells/leaf_data.py:149-150` how the corrections `y_port` are split and in `cells/columns.py:214` which ports a leaf carries, and as the rule in `assembly/index_checks.py:131-135`. The three formulas were compared. The arguments are block numbers; that a group number is the block number is tested by `check_group_layout`. *Callers:* 570, 606, 1158, 1163, 1171, 1176, 1191, 1207, 1211, 1215. *Open:* nothing.

## `CellForm.memoized` (lines 1422-1428)

*The list calls this exact, with high doubt. No test of the program would see a wrong reuse, so it is written like a contract.*

**Assumes.** A call gives a key and a function that makes a matrix, a list or a table of matrices.
- **The key determines the exact object**, within one store. *Caller: all 27 call sites, in the table below. The second reader went through it line by line. No line of the program tests it.*
- One store belongs to one cell, one q, Q, d, one kind of arithmetic, one list of harmonics. *Test: 1337-1340.* It also belongs to one set of field coefficients, one θ_B and one `xi_volume`. *Caller: `cells/block_leaves.py:278` makes the store anew in each run of `CellLeaves.run`; fields and options are those of the run (:231, 247, 301, 329, 335; `cells/block_zero.py:402-404`). Block 0 passes no `xi_volume`, which means 0, and occurs only in a run with 0 (`cells/block_leaves.py:452, 456-460`).*
- Nobody changes a stored matrix afterwards. *Caller: at the 27 sites values from the store are only read, multiplied, cut, or added into other matrices. The local change at 849 is made in a matrix that is not in the store. 294-295 copy the lists before the elimination empties them.* The tables `K0` and `shifted` are changed on purpose: they get new entries under their own complete keys.
- A stored object was made without a report of a fault that was thrown away. *`cells/block_leaves.py:282-292`: after a fault, and after any failure in block 0, the store is emptied. If a call fails without a fault, only finished objects are in the store, since the entry is made after the function has returned.*

**Concludes.** The returned value encloses the exact object that the key and the store determine, whether it is taken from the store or made now. Changed: possibly one new entry, and counters of its size. Without a store the object is made each time. If the store has no room for it, it is returned but not kept (`store_keep`, 59-69). Two calls need not give the same bits: block 0 uses another limit between short and long products (`cells/block_zero.py:395`, `cells/block_leaves.py:276`), but both results enclose the same exact object.

**The keys.** "Key of j" is n of the mode with the six numbers that determine K₀. It determines the geometry, K₀, S_j, V_j, Ω_j. All K₀ of one store come from the table `K0` of this store, so one key means one K₀, bit by bit. Harmonics are given by their label.

| line | object | in the key, besides its name |
|---|---|---|
| 294, 295 | tables of S_a and L_a, all harmonics | nothing: fields, d, Q |
| 309 | some of them side by side | list of the harmonics, in order |
| 370, 371 | tables of K₀ and of S, V, Ω | they have their own keys: abs(n) or n, and six numbers |
| 420, 431, 443, 486 | P\*GP, energies, row matrices, two Gram matrices | key of j; z₁ and Q are in the header |
| 635 | [−Ω\*Σ_a, S\*L_a]·[Ω_j; V_j], stacked | key of j; key of i and harmonic for each i, in order |
| 671 | matrices of `_curl_pairing`, side by side | key of i; key of j and harmonic for each j, in order |
| 821 | Gram matrices of the tails | harmonic; whether the third matrix is needed |
| 851 | U\*XU of `_xk_diagonal` | key of j; for each harmonic the numbers of the target, or "none"; w_α, θ_B, r_low are fixed in a store |
| 878, 879 | rows of W, O; with factor r | nothing: fields, q, d, Q |
| 993 | Gram matrix of the row tails | "tail" or "band", s₀, s₁ − l, part, set of the n of the rows; for a band mode also whether Lam_v is "none", which decides the kind of rows |
| 1023 | R_is for all seers | key of s; n of the seers, in order |
| 1109 | `full` for x = 1, 0 | harmonic |
| 1156 | R_ij | n of i, harmonic, key of j; never kept, since part AB has no store |
| 1195 | R_ij side by side | n of i; harmonic and key of j for each j, in order |
| `cells/band_closing.py:124, 140, 144` | source matrices of a band mode | harmonic, key of j; at 124 also k |
| `cells/band_closing.py:129, 134, 137` | row matrices of a band mode | n of i, s₀, s₁ − (l of i) |
| `cells/band_closing.py:223` | port columns of a band mode | not reached in a certified run |

Some entries of the store are made without `memoized`: `cell` (1339), `w_alpha` (757-758), the parts A (1481), and `closing_data`, `closing_memo` (`cells/band_closing.py:297, 324`). They belong to the functions that make them.

One key is subtle. At 993 the matrix depends on the order of the rows, but the key holds only the set of their n. The order is always that of rising n: `cells/block_leaves.py:177, 234, 245`, `cells/block_zero.py:397-401`. In parts made for one mode only, the set has one element. The test functions ψ depend only on n, and a = (label of i) − s follows from the key.

**Computes.** Nothing.

**Why.** If the key determines the exact object, then an enclosure made at the first call is an enclosure at each later call.

**Used by.** The 27 lines of the table (20 in this file, 7 in `cells/band_closing.py`).

**Open.** Nothing. On the first assumption: the table settles it: at each site the key fixes the exact matrix. This rests on the callers, not on a test.

## `CellForm._part_A_signature` (lines 1430-1449)

*The list calls this exact, with high doubt. Its result decides whether a whole part A is used again, and no test would see an error. So it is written like a contract.*

**Assumes.**
- The list `modes_A` contains all own modes and all modes s for which s ± a is an own mode for a harmonic a. *Caller: 1456-1458, the only call.* With a the list has −a (*data check `count/models_check.py:119-122`*), so both signs give the same set.
- Fixed within one store: cell, m, fields, kind of arithmetic, w_α. *`memoized`; w_α: 757-758.*
- Comparison of keys is comparison of numbers by value. *Specification: Python.* −0 equals +0, which is right here. "Not a number" equals nothing, except that Python takes one and the same object inside two tuples as equal. This does no harm: such a number stops the run when it becomes a fraction (`arith/balls.py:101`).

**Concludes.** Output: a tuple; nothing is changed. If two forms with the same store have the same tuple, then their parts A enclose the same exact matrices, in the same order of the own modes. The tuple contains, in the order of the lists:
- for each mode: l relative to the own block, share of the own block, n, λ_s, λ_v, β_s, β_v; for an own mode also "has rows" and the six numbers for K₀;
- for each band mode: n, relative l, Lam_s, Lam_v, share of the own block;
- q, Q, θ_B, `xi_volume`.

**What part A reads.** All functions were gone through with this question. Own modes: n (geometry, rows, labels), the numbers for K₀ (384), λ_s, λ_v (1032-1034), β_s, β_v (777-778), "has rows". Modes of other blocks: n, relative l, β_s, β_v, λ_s, λ_v, share. Band modes: Lam_s, Lam_v, share. *Not read:* the energies, a_\*, A_\*, y_\*, x_\*, υ, τ, ω, γ, the closing rules, holds, ports, `info`, the kind of frequency form. The number l itself enters only through differences: the first term of the own rows and the geometry depend on n alone.

"Has rows" of a mode of another block is not in the key. It could only change at which moment `_drive` treats a tail, not the sum. All modes have rows anyway.

**Computes.** Choice and order of entries. No rounding.

**Why.** Equal inputs, fixed data and the same steps give enclosures of the same exact matrices.

**Used by.** `_load_snapshot` (1459).

**Open.** Nothing. As for `memoized`, this rests on the list of what part A reads, not on a test.

## `CellForm._load_snapshot` (lines 1451-1514)

*The list calls this exact. It supplies the whole part A of the form, so it is written like a contract.*

**Assumes.**
- The form is new: F = 0, F_j = 0, t_j empty, part "B" with a store. *Caller: `assemble` (1249-1250).*
- The inner form of part A returns F, F_j, t_j, the column lists and the texts of w_α, with F_j exactly 0 outside the listed columns, and without any H_j. *Contract of `assemble`, conclusions 2 and 3, and of `_finish_form`.*
- `park_snapshot` returns copies of the lower triangle of F and of the listed columns of the F_j. *Its contract on the page of `cells/elimination.py`.*
- *If a common part A is given:* it was made for this cell by `common_part` from a list of blocks that contains l, all with the same q, Q, θ_B, `xi_volume`; within one store there is only one such part. *Caller: `cells/block_leaves.py:311-315, 323, 331`.* The own modes are the same n in the same order. *Test 1468-1471 with groups. Without groups only their number is tested; there the lists are all n = −J…J (`cells/block_leaves.py:234, 245, 177`).* The form has no added columns. *Test 1464.*
- The strips F_j of the outer form are not used while the inner form lives, since both may lie in the same host memory. *Line 1478 drops them before, 1485 makes new ones.*

**Concludes.** Outputs: F, F_j, t_j of the own modes; an entry `part_A` of the store (older ones are dropped first, so that with the new one at most 1 stays if the form has several own modes, and at most 128 if it has one); `info['shares']` gets the two tables w_α at its end, first w_s, then w_v. They are the texts that `_finish_form` made of `w_alpha` in this order (`cells/elimination.py:577`), and a fraction is read back exactly from its text. The inner form has no `info`, so nothing is entered twice; some other entries of the store are removed and some classes of it are closed for new entries (1486-1489), which costs only time. Nothing is returned.
1. *No common part:* F (lower triangle), F_j, t_j enclose the exact part A of this form. The added columns are 0 so far. The places above the diagonal of F are 0 or copies; nobody may read them.
2. *Common part:* they enclose a part A′ with value(A′) ≤ value(part A of this block), for all y and v.
3. F_j is exactly 0 outside the groups in t_j, and no H_j is set.

For 2 the following is needed, besides the section of `common_part` on the page of `cells/block_leaves.py`. *No term is missing in A′.* For an own mode j and a harmonic a the target j + a is a mode, a band mode, or its block lies outside the range of the cell; in the last case `_xk_diagonal` has no term. The list of A′ contains the relative targets of all blocks. So a target missing in A′ is missing in the list of l too, and then its block lies outside the range. A target that A′ has in addition only subtracts more.

**Computes.** If the key is not in the store: the inner form (1479-1480), then its copies. Then the copies are put back. Let N₀ = the number of all ξ and x, c = the number of added columns. A row or column with number < N₀ stays; one with number ≥ N₀ (a multiplier) moves by c. The names in t_j are numbers among the own modes and are turned back into numbers of the list. No rounding.

**Why.** Both forms have the same own modes in the same order, so their ξ, x and u have the same lengths, and only the added columns stand between x and u. `park_snapshot` cuts the rows at N₀, so no strip has rows of both kinds. Copies are exact (`Common/Assumptions.md`, section 8, L12 (a); the strips are copied to the card without waiting, `cells/cell_form.py:1506, 1514`).

**Used by.** `assemble` (1250).

**If it fails.** The error leaves `assemble`; nothing of the form is used. The entry of the store is made only after the inner form is complete (1481). After a report of a fault the store is emptied (`cells/block_leaves.py:282-292`).

**Open.** Nothing.

## `CellForm.check_group_layout` (lines 1516-1520)

Exact test: in parts A and B, if there are groups, the group number of every mode of the list must be its block l; otherwise the call is refused. In part AB nothing is tested. After a pass callers may read a group number as an l. They do so in the keys with numbers relative to the own block (1020, `cells/band_closing.py:196`), in `ports_reach` with a group as argument (1163, 1171, 1176, 1207, 1211, 1215) and in the choice of port columns by block (1208, 1212). Without groups there is one block and no port. In part AB the same is true by *caller*: `cells/leaf_data.py:216` gives each block itself as its group, and `cells/block_leaves.py:149, 181` keep this. No assumption. *Caller:* `assemble` (1251), after `_load_snapshot`; the inner form has made its own test. *Open:* nothing.

## `cell_form` (lines 1523-1525)

**Assumes.** The arguments describe one block l of one cell.
- *Arithmetic:* a `BallBackend`. *Callers: `cells/block_leaves.py:276`, `cells/block_zero.py:395`.* For other arithmetic nothing is claimed.
- *Cell, m, fields:* as in `CellForm.__init__`; the fields for −a are the conjugates of those for a. *Data check `count/models_check.py:119-122`.*
- *Modes:* all resolved modes of the own block that belong to this form, the resolved modes with |n| ≤ J of all blocks joined to it by a shift, and further modes with ports. (For block 0 of an uncoupled cell a form has one n only, also in the other blocks; there all harmonics have n = 0, `cells/leaf_data.py:79`.) *Band:* all other resolved labels joined to an own mode by a harmonic. *Callers: `cells/leaf_data.py:93, 101-105, 391-398`; data check of the band list `assembly/index_checks.py:1056-1064`.* If a label were missing in both lists, its cost would be paid by nobody.
- *Numbers of the modes:* β_s, β_v, λ_s, λ_v > 0, τ > 0, γ > 0 where there are holds, Lam_s > 0, and Lam_v > 0 or "none" for |k| ≥ 2; 0 < θ_B < 1. *Tests and data checks: see `xk_constant`, `_xk_diagonal`, `tail_terms`, `row_terms`, `_hold_columns`.* That these numbers are right bounds is not assumed.
- *Groups:* `share`, `group_of`, `own`, and the closing rule if there is more than one block. *`cells/leaf_data.py:95, 106-107, 216`.*
- *Options:* q, Q, θ_B; `xi_volume` (0 if missing); a store or none; a store for closing matrices; memory limits; `frequency_form`; a common part A; `hold_owner`; `part` only from 1479.
- No fault is reported. *Read later: `cells/elimination.py:203, 249`, `cells/block_leaves.py:377, 435`, `cells/block_zero.py:423`.*

**Concludes.** Outputs: the return value; `info` with the closing matrices (as keys), the matrices K₀, the tables w_α, and reports; the stores; the global tables of geometries and products. If ports are present and the form is large, the caller's port tables are emptied (`cells/elimination.py:565-567`; more than 20,000 unknowns and more than one mode). No later form misses them: for l ≥ 1 they are made for this one call (`cells/block_leaves.py:336`); in block 0 only an uncoupled cell makes several forms from one table (`cells/block_zero.py:394, 397`), and there a form of this size is refused (`cells/block_zero.py:405`).

Let 𝓔_l(y, v) be the sum of the ten amounts in the section of `assemble`, v = (z, u), where z = (all ξ, all x, κ, ζ, η) and u are the multipliers. Let 𝓔_l^ω be the same with the frequencies ω in item 5.
1. *Without `frequency_form`* (one coupled block with columns, and block 0): a pair (H, L) of order `n_x`, and a table with the order of the unknowns (`n_xi`, `off_x`, `n_x`, …, see `_offsets`). The words below the diagonal are finite. **If the diagonal is finite too,** then for the lower triangle of H + L and all z: z\*(H+L)z ≤ sup_u inf_y 𝓔_l(y, z, u), and the y-part of 𝓔_l is positive definite. That the diagonal is finite is not tested here; the next step of both callers refuses the pair otherwise (`eliminate_front`, first conclusion on the page `arith/front.md`: if it returns with no raised pivot, all words of the lower triangle were finite; `arith/front.py:386, 406`, called at `cells/block_leaves.py:374` and `cells/block_zero.py:416`). The pair lies in the memory of F, which this call made (1328, 1484). No store and no other object holds it: the snapshots are copies, which 1503-1514 writes into the new F, and `eliminate_y` gives back F's own memory. So the caller may write into it.
2. *With `frequency_form`* (ω = 0 in the arguments): a `FrequencyForm`. Its matrix M(ω) satisfies w\*M(ω)w ≤ inf_y 𝓔_l^ω(y, w) for all w = (z, u) and all real ω. The y-part of 𝓔_l^ω is positive definite.
3. *Part A* is never asked for through this function.

Conclusions 1 and 2 hold in a run that ended with PASS: the lower limit of the factors c comes from later tests (Assumes of `_xk_diagonal`).

*Several blocks with one form* (`merged`, `cells/block_leaves.py:131-150`): β, λ, Lam and the shares of the sources occur in 𝓔_l only in terms −|·|²/(number·share), also in the factors that are rounded up. So smaller numbers make 𝓔_l smaller.

*What the form reads* (needed by `class_key`, `cells/block_leaves.py:105-128`). Of an own mode: n, l, e, e_ω, a_vK, a_om, a_s, a_v, A_om, A_s, A_v, y_\*, x_\*, υ, ω, τ, λ_s, λ_v, β_s, β_v, γ, "has rows", the numbers for K₀; with ports also `y_port`. Of a mode of another block: n, l relative to the own one, β_s, β_v, λ_s, λ_v, "has rows"; with a port matrix also the numbers for K₀. Of a band mode: n, relative l, Lam_s, Lam_v. Of the groups: share, group, closing rule. The closing matrices read in addition the frequencies of reference, the closing base or, without one, e, e_ω, a_vK, A_om, A_s, A_v, and the band weights, also of modes of other blocks; wherever one of these is read, it stands in `closing_key` (`cells/band_closing.py:19-28, 326-327, 372-408`).

**Not concluded here: that 𝓔_l lies below the exact form of the cell.** This function only guarantees that the program computes a lower bound of 𝓔_l. The other step is a theorem about the ten amounts, summed over all blocks. It stands in `Audit/Common/CellForm.md`: the formula in section 4, the statement in section 5, the hypotheses (H1) to (H12) with their suppliers in section 6, the proof in section 7. It includes that A_om, A_s, A_v pay for all that is left out between two y-parts: in one block, between blocks, and with band modes (steps 4, 5, 7).

If a test fails, nothing is returned, and the callers record a failure for the blocks concerned (`cells/block_leaves.py:304, 339`). They read neither `info` nor a part of the form.

**Computes.** The constructor, then `assemble`.

**Why.** The constructor and `assemble` get the assumptions above. Let q(y, v) be the value of F°, F_j°, H_j° before 1265. By conclusion 4 of `assemble`, q(y, v) ≤ 𝓔_l(y, v) for all y and v. `part` is not in the options of the callers, so `_finish_form` goes its way 2 or 3 (4 below).
1. *Without `frequency_form`.* The conclusions 1 and 2 of `assemble` are the assumptions of `eliminate_y` on F, F_j, H_j and the touch lists. So, if the diagonal of the pair is finite, every H_j° is positive definite and z\*(H+L)z ≤ sup_u inf_y q(y, z, u). For fixed (z, u), q ≤ 𝓔_l for each y gives inf_y q ≤ inf_y 𝓔_l; then the same for the supremum over u. The order of the unknowns is that of `_offsets`, handed on by `_finish_form`.
2. *With `frequency_form`.* All ω in the arguments are 0. 𝓔_l^ω and 𝓔_l differ only in item 5, through G_i = (y0 + z₁ yZ)P + iω_i yV P. So 𝓔_l^ω = 𝓔_l + 2Σ_i ω_i Re u_i\*(i yV P)T_i. The matrix i yV P is `own_row_freq[i]` (`_own_terms`), which `FrequencyForm.__init__` calls V_i. The form q_ω of its section is q plus the same sum. So q_ω ≤ 𝓔_l^ω for all real ω, y and w, and conclusion 1 there gives w\*M(ω)w ≤ inf_y q_ω ≤ inf_y 𝓔_l^ω. The H_j° are positive definite by the same section. For the kind "uncoupled" it needs conclusion 5 of `assemble`; that all harmonics are (0, d) then is supplied there.
3. *The y-part of 𝓔_l.* Put v = 0: Σ_j y_j\*H_j°y_j = q(y, 0) ≤ 𝓔_l(y, 0) = 𝓔_l^ω(y, 0). The left side is > 0 for y ≠ 0. (𝓔_l may join y_j and y_k in amount 8, q does not.)
4. *Part A.* The callers' options have no entry `part` (`cells/block_leaves.py:247, 329-332`, `cells/block_zero.py:403`); only 1479 sets it.
5. *Several blocks with one form.* By the table of `assemble` β and Lam occur in amount 4, λ and α in 6, Lam and α in 9, each time in the denominator of a positive factor before −|·|². If a denominator gets smaller but stays > 0, the factor grows. The rounding upwards of the factors of 4 only adds to this.
6. *What the form reads.* The list was compared with all places in this file and in `cells/band_closing.py` that read a number of a mode, of a band mode or of a target. This is reading, not a proof from a contract. (A second reader searched both files and `cells/elimination.py` for every place that reads a number by its name, and found only names of the list.) ∎

**Used by.** `cells/block_leaves.py:334` (blocks l ≥ 1; result used at :357-439), `cells/block_zero.py:402` (block 0; :406-424). `checks/selftest_stage.py:823, 846, 1753, 1758` are tests of the program itself.

**Open.**
- **[glue]** The two leaves of a closing must use the same matrix; only 64-bit keys are compared. See `row_terms`.
- *Not concluded here; shown on another page.* The pages of `cells/block_zero.py` and `cells/block_leaves.py` need "the pair is below the exact form of the cell". Conclusions 1 and 2 give only "below 𝓔_l". The rest is the theorem in `Audit/Common/CellForm.md`, section 5. It is relative to the hypotheses of section 6. (H12) is the first item here; what else is taken for granted for the others stands there under Open. The proof there is by hand. Readers other than its writer did every step again and found no false step. It is also proved in Lean (`Common.CellForm.leaves_below_form`), relative to the same hypotheses (`LIMITS.md`, section 5).

## What the calls into `arith/` hand on

The pages of `arith/backends.py` and `arith/balls.py` leave four things to the callers. For the lines of this file they are collected here; they were found by reading, and no line tests them unless one is named.

**Equal inner lengths.** A long product does not test them. Besides the places named in the sections of `lg_tables`, `_curl_pairing`, `_cross_port_columns`, `row_terms` (also for `_row_terms_part_B`), `tail_terms` and `_hold_columns`:

| line | common length |
|---|---|
| 247, 248 | the number of rows of the Y_j and R_k, equal by the first assumption of `subtract_square` |
| 359 | n_y: X has n_y columns in its y-part, K₀ has n_y rows |
| 598; 599 | 3n_S: Ω_i and the tables Σ_a; 9n_S: S_i and the tables L_a |
| 634 | 3n_S + 3n_V: the pieces cut at 621-623, and [Ω_j; V_j] |
| 576, 578, 608, 614, 644, 647 | len T of the mode whose port matrix is a factor |
| 850 | 9n_S + 3n_V: X, and the rows of S and V |
| 979, 1025 | 3n_S + 3n_V: rows of low degree of the W-part and the O-part, and [Ω; V] |

The products at 394, 719, 723, 831 and 834 have a small inner length (9, or at most 24) and take the short way, which tests it (`arith/balls.py:1082`). At 483, 733, 738 and 992 a matrix is multiplied by itself.

**Lists of places.** `accumulate` tests its lists with `guard_indices` (`arith/balls.py:1131-1146`). For lists made by `dev_index` it stops before anything is written. For strips and shifted lists the test runs on the card, and a report comes only after the writing. `add_into` makes the same test (`arith/backends.py:340-341`). At 1092 it stops before the writing; in the other calls the lists arrive as a column and a row, so the test runs on the card and the report comes after the writing. So the lists must be right by construction, and they are:
- `ix_x` and `ix_rows` are disjoint intervals in 0, …, N − 1 (`_offsets`). `ix_hold` and the port columns lie in the added columns, the ports in the last places. The places of the ports of one block are different and inside (`cells/columns.md`, `port_matrices`, conclusions 2 and 3).
- So the calls of `add_into` at 615, 616, 646, 1089, 1090, 1092, 1096, 1102, 1103, 1160, 1161, 1165, 1166 name no place outside and none twice, and the part that is added has the size of the place.
- 233 uses pieces of a list that was tested before; 687 and 689 use pieces of a list of port columns.

**No common memory.** The target of `accumulate` or `add_into` is F, an F_j, or a matrix made in the same function (152, 161, 831, 833, 849). What is added is a new product, a part of one, or a stored matrix. It is never a part of F or F_j.

**Small low words** (`Audit/Common/Words.md`, section 2). A product with more than 2,000,000 columns takes the one-pass way, and this needs small low words, not only |l| ≤ 2u|h|. By their shape such products can occur at 261, 394, 719, 723, 831 and 834. There:
- The left factor is a table of plain doubles with low word 0.
- The right factor at 261, 719 and 723 is an output of `FieldMultiplier.__call__`, at 831 and 834 it consists of outputs of `hm` and of their conjugates. These are results of `mm` and `hm`, which have |l| ≤ u|h| (`Audit/arith/backends.md`); a conjugate or a new order changes no modulus.
- The right factor at 394 is the matrix S after the shift: the y-part of the S of the geometry, and an output of `evaluate`. Each block of the S of the geometry is an output of `mm` or `evaluate`, a selection of unknowns, or 0 (`cells/cell_geometry.py:399-514`, by reading); for n < 0 it is the conjugate of such a block (`cells/cell_geometry.py:153-183`). An output of `evaluate` encloses in the full sense, so its low words are small.

All other factors in this file are small too, since they come from the functions of `arith/backends.py` (its page, `BallBackend.mm`, "Low words"). So it does no harm if another product is as wide. The enclosure of these products holds as on that page. The two wide products inside `cells/cell_geometry.py` (267, 275) belong to that page.

## Other functions

| function | class | what it does, or which test decides |
|---|---|---|
| `store_class` (35-37), `nbytes` (40-50), `store_fits` (53-56), `store_close` (72-75) | glue | size and budget of the store; they decide only what is kept |
| `store_keep` (59-69) | glue | keeps a value if there is room, and returns it in any case |
| `PaddedPortData.__init__` (92-94), `ModeData` (103-104) | glue | containers |
| `LazyProducts.__init__` (110-112), `LazyProducts.__missing__` (114-116), `LazyHarmonicTable.__init__` (122-124), `LazyHarmonicTable.__missing__` (126-127) | glue | tables that make a missing entry when it is asked for; the first runs the last postponed call and then looks again |
| `split_by_group` (169-175) | glue | sorts a list by block, the order within a block stays; used at 572, 1194 and, not in a certified run, `cells/band_closing.py:217-218` |
| `curl_combine` (257-261) | part of `lg_tables` | product with a fixed table |
| `_field_tables.strain` (286-292), `joins_own` (298-303) | parts of `_field_tables` | the tables of S; whether a harmonic joins two own modes |
| `K0_for.midpoint` (332-333) | part of `K0_for` | middle of a ball matrix, for the proposal K₀ |
| `_substitution.shift` (357-360), `two_sided` (362-363) | parts of `_substitution` | X ↦ XP and X ↦ P\*XP |
| `_own_terms.weighted` (417-423) | part of `_own_terms` | combination of three Gram matrices |
| `drop_y` (452-455) | part of `band_terms` | sets the columns of y to 0; called only at `cells/band_closing.py:165`, which needs ports on the band: not in a certified run |
| `xk_constant.r_step` (469-473), `grams` (479-484) | parts of `xk_constant` | the number c(k); two Gram matrices |
| `_own_and_cross_potentials.source` (514-516), `yy_block` (546-547), `stacked` (632-634) | parts of it | number of the mode i − a; y-part of a matrix; the stacked product |
| `_cross_port_columns.chunk` (660-661), `whole` (668-670) | parts of it | piece of the port columns; matrices side by side |
| `_xk_diagonal.weights_w_alpha` (742-751) | proposal | the weights w_s, w_v; decided by the test at 764 and by `assembly/index_checks.py:1150-1168` |
| `_xk_diagonal.as_complex` (713-714), `tail_gram_matrices` (716-738), `L_G_tail` (717-720), `factors` (770-787), `rounded_up` (811-812), `stacked_rows` (814-815), `float_data` (817-818), `gram_on_Ux` (842-850) | parts of `_xk_diagonal` | Gram matrices of the tails, the factors c and their rounding, U\*XU |
| `_row_tables.field_rows` (872-876) | part of `_row_tables` | the products of the fields with polynomials |
| `as_complex` (895-898), `stack_tests` (900-904), `batched_mm` (906-909) | glue | change of type; a stack of matrices; batched product |
| `_cross_rows` (950-965), `pick` (956-960) | parts of `need` | the vector product of two triples |
| `drop` (967-971) | glue | empties the row tables and the list of postponed calls |
| `leak.gram_matrix` (990-992) | part of `leak` | X\*X |
| `tail_terms.stacked` (1010-1014), `leak_key` (1019-1020) | parts of `tail_terms` | rows of all seers side by side; the key |
| `_hold_columns.masked` (1063-1065), `rhat_coefficients` (1067-1074) | parts of `_hold_columns` | row numbers of a mask; coefficients of r̂ times a polynomial |
| `_band_tables.table` (1107-1109) | part of `_band_tables` | one table on demand |
| `_y_strips` (1342-1345) | glue | zero matrices F_j for the own modes, by `zero_strips` |
| `dev_index` (1347-1351), `as_cx` (1353-1355), `real_data` (1357-1359) | glue | index list, complex matrix, real matrix on the card; no rounding for the 32-bit and 64-bit data given |
| `_ports_setup` (1377-1392) | glue | tables of w_j and ρ_i for the labels that are modes of the form; the last p added columns are the ports |
| `share` (1394-1398) | glue | share of a block in a mode as an exact fraction; 1 without groups |
| `port_cols_w` (1406-1408), `port_cols_u` (1410-1412) | glue | places in v of the ports of the block of a mode |
| `port_cols_of_block_w` (1414-1416), `port_cols_of_block_u` (1418-1420) | glue | the same as port numbers, by block |
| `_part_A_signature.enters` (1435-1438), `entry` (1440-1444) | parts of `_part_A_signature` | which numbers of a mode are in the key |
| `_load_snapshot.components` (1497-1500) | part of `_load_snapshot` | the three arrays of a ball matrix, not copied |
