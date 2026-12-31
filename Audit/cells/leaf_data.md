# cells/leaf_data.py

A *leaf* is the quadratic form of one cell K = (r₁,r₂)×(z₁,z₂) and one angular block L. This file makes the numbers that enter it, not the matrix itself.
A *mode* is a pair (n,l). It is *resolved* on K if |n| ≤ J and |l| ≤ top, where J and top belong to K. A *band mode* has |n| > J and |l| ≤ top. The field of K has finitely many harmonics (a,d); the d ≠ 0 are its *shifts*.
For d > 0 let σ_d, γ_d, w_d be upper bounds of the suprema of the strain, the gradient of the vorticity and the velocity of the part of the field with shift d.
Each block sees modes of other blocks through the shifts. Their cost is split between the blocks by exact fractions (*shares*) and by squares with free positive lengths η, ell and factors β.
Results go to `cells/cell_form.py` and `cells/band_closing.py` (the matrix), and as a list of the numbers used, the *book*, to the later tests in `assembly/index_checks.py`.
No function here except `cell_suprema` works on the card. RN is rounding to nearest, u = 2⁻⁵³, UP = 1+10⁻¹² as a double.
*The rerun* is `checks/underflow.py:104-171` (page `checks/underflow.md`, `cell_range`). It forms the numbers of this file again, in another process, and notes the smallest and the largest product, quotient and square. Its numbers are those of the leaf bit for bit only with the same library and the same kind of machine (`Assumptions.md`, section 8, L10). Even then η, η_low, the terms of y that contain them, and the charge υ of `mode_charges` agree only up to a factor 1 ± 2⁻²¹, because Python may add the numbers of the rerun in another way. For these the range follows only from the sharper limits 10⁻¹⁰⁰ and 10¹⁰⁰ (*later test `checks/side_conditions.py:616-622`*); see conclusions 2 and 6 there.

## `cell_suprema` (lines 52-67)

**Assumes.**
- The field is real: the coefficient at (−n,−l) is the conjugate of the one at (n,l). *Test: `cells/suprema.py:180-182`, all entries equal; an entry that is not a number fails it. The partner must be in the list, else `cells/suprema.py:105` stops.*
- The strain is a symmetric matrix. *Test: `cells/suprema.py:184`.*
- Sides of the cell are exact differences of doubles, and oversampling is at least 2. *Tests: `cells/suprema.py:199-201`, `cells/suprema.py:173`.*
- At most 16 different l ≥ 0 with a coefficient that is not 0, for each field. *Test: `cells/suprema.py:117`.*
- Coefficients are finite. *Data check: `count/models_check.py:99-102` (each array of the cell models; demanded at `count/models_check.py:364-365`), `checks/side_conditions.py:679-681`.*
- The methods of `CellSuprema` give upper bounds. *Their contracts, page `cells/suprema.md`.* This function does no estimate itself.
- The accuracy of the cosine, and the maximum over an array with an entry that is not a number, as `CellSuprema` needs them (page `cells/suprema.md`). *Specification: `Assumptions.md`, section 8, L10 and L6.*
- The option for the parts by shift is on. *Caller: `cells/suprema_stage.py:51-52`, the only call.*

**Concludes.** Three outputs; no argument is changed.
- Seven constants. `lambda` is at least 0 and at least the largest eigenvalue of the strain at every point and angle; the maximum with 0 is taken at line 59. `lambda_prime` is the same without the mean over both angles. `g0` and `g_prime` bound the operator norm of the mean of the gradient of the vorticity and of the rest. `W` and `Omega` bound velocity and vorticity; the leaves read them only in a comparison key. `kappa` is at least √(7/2) if all coefficients of that gradient have trace exactly 0, and at least 3/√2 otherwise (*constants tested in fractions: `checks/clauses.py:678`, `checks/clauses.py:683`*).
- For each shift d > 0 the triple (σ_d, γ_d, w_d). They bound, over the cell and the angle θ, the norm of Σ_n f_(n,d) e^(inθ) for strain, gradient of the vorticity and velocity. The same numbers serve −d, because the field is real.
- For each d > 0 five numbers: bounds for strain, gradient of the vorticity, velocity and vorticity of the real field that consists of all harmonics with l = ±d, and the constant kappa of that field.
- Every bound of a norm is finite and either 0 or at least about 10⁻⁹⁰ (`cells/suprema.py:148`, `cells/suprema.py:155-158`). So later products do not underflow for that reason.
- Without the option the third output is empty. No certified call does this.

**Computes.** The suprema named above. Steps: the shifts d ≠ 0 in increasing order; the seven constants; one maximum with 0; three suprema for each d > 0; four more for the field restricted to |l| = d. No rounding of its own.

**Why.** Each output is an output of `CellSuprema` for the whole field or for the restricted field, which is again real, since (n,d) and (−n,−d) are kept together. The constant is a finite number (test above), so the maximum with 0 only makes it larger. A fault on the card is asked for inside each supremum (`cells/suprema.py:249`, `cells/suprema.py:268`). All its kernels run on one stream; the only other stream in `cells/` belongs to `cells/block_leaves.py:277`, another stage.

**Used by.** `cells/suprema_stage.py:51`. The numbers are stored as doubles without change (`cells/suprema_stage.py:116-128`), read again at `cells/leaf_setup.py:391-394`, and used at lines 83-90, 121, 142-144, 166-167 and 360-365 of this file, at `cells/suprema_stage.py:75-79`, `checks/underflow.py:115` and `checks/side_conditions.py:416`.

**Open.** Nothing.

## `CellBlock.__init__` (lines 73-107)

**Assumes.**
- The stored suprema are those of `cell_suprema` for the same field. *`cells/leaf_setup.py:385-394`; the set of shifts is compared at line 84.*
- The harmonics are symmetric under (a,d) → (−a,−d). *Tests: `assembly/index_checks.py:283-286`, `count/models_check.py:119`.*
- The error bounds of the cell are upper bounds. *Contract of `field_constants`, page `cells/charges.md`; it also demands that every harmonic of the full field has a model, is folded, or lies in a class (`cells/charges.py:245`).*
- Options: 0 < c < θ < 1, positive caps for the shares, no ports on the band. *Tests: `count/count.py:80` (c > 0), `checks/mode_rule.py:58`, `checks/mode_rule.py:61-62`, `checks/mode_rule.py:65`; the other sets of options agree with that of block 0 outside nine named options (`count/count.py:108`).*

**Concludes.** The object, with these fields (all others are described with the functions that set them):
- shifts: all d ≠ 0 in the field, symmetric; blocks: L and all L+d with |L+d| ≤ top; `|L| ≤ top` is tested at line 92.
- C: upper bounds of the constants of the true field, model plus error, in a new table.
- top: the last resolved block of K (all cells have the same, `checks/clauses.py:806`).
- beta[d]: the exact fraction of a 32-bit number, equal for d and −d; own = 1 − Σ_d beta[d], without rounding. That beta[d] > 0, own > 0 and the sum is at most 1 is tested later, in fractions, from the book: `assembly/index_checks.py:960-964`. The same line demands equal values in all blocks.
- an uncoupled cell has only harmonics (0,d): line 79.
- hold columns: kept only if one of them lies in the own block. Ports: as `column_data` gives them.
- extra modes: always empty in a certified run. A port reaches only the own block or L+d for a shift d (`cells/columns.py:201-215`, since ports on the band are off), and these blocks are already in the list.
- *Block 0 in real form.* The call has L = 0 and the flag for the real form. The flag is read at three places only: at lines 96-97, where the ports of both signs are taken together and the hold columns of block 0 are kept, and at line 459, a mark in the book. So shifts, blocks, constants, shares, the numbers of the modes, the band list and the hold columns are those of L = 0 in the sense of all sections below. The extra modes are empty here too: with the flag `column_data` takes the fields for which l or −l reaches block 0 (page `cells/columns.md`), and these lie in block 0 or in a block at the distance of a shift.

A failed test here is not caught for blocks l ≠ 0, because the call stands before the `try` (`cells/block_leaves.py:240`): the program stops. For block 0 it is caught at `cells/block_leaves.py:304`; the block is marked as failed, and `count/leaf_stage.py:87` then stops the stage.

**Computes.** Sets of whole numbers and exact fractions. The only rounded step is beta[d] = the 32-bit number next to min(β_max, g·w_|d| + b). Here b is the option `beta_add`, or β_max/4 if that option is 0. It is a free number, so its error does not matter.

**Why.** The sets are finite and written down directly. Equality for ±d holds because only |d| enters.

**Used by.** `cells/block_leaves.py:240`, `cells/block_zero.py:391`.

**Open.** Nothing.

## `CellBlock._lengths` (lines 118-130)

**Assumes.**
- The least length η_min of the options is positive. *Test: `checks/mode_rule.py:63-64`; equal in all runs: `count/count.py:108`.* That test lets +∞ pass; finite is supplied by the fraction named in the next item.
- The value is not rounded to 0 in 32 bits. *Test: the rerun, `checks/underflow.py:174-181`, on every cell and every set of options, demanded at `checks/underflow_stage.py:42`. It demands more than 10⁻³⁰, far above 2⁻¹⁵⁰; so the factor 1 ± 2⁻²¹ between the two values does no harm.* It is not rounded to ∞ either: the exact fraction of the length is formed at `assembly/index_checks.py:1028`, and ∞ has none, so the program would stop.

**Concludes.** Two fields, η and η_low, both positive and finite. Nothing else is needed: any positive η is allowed, as long as both leaves of a pair of blocks use the same one. If the option for the gain is 0 or there are no shifts, both are the double η_min, not rounded to 32 bits. Since the gain is positive (same test), only the second case occurs in a certified run. If no cap is set, η_low = η. The suprema are finite by `cell_suprema`; and even a quotient that is not a number would only make the minimum fall back to s.

**Computes.** Free numbers. Let T = K9·Σ_d γ_|d| with K9 ≥ 3/√8, and let s be the gain times the distance of the centre of the cell from the origin. Then η is the 32-bit number next to max(η_min, min(s, (margin + 0.02λ)/T)). For η_low the term 0.02λ is replaced by its minimum with the cap.

**Why.** The maximum with η_min > 0 is at least η_min, and rounding to 32 bits keeps it positive by the first test above. The rounded number itself is used from here on, so no error has to be counted.

**Used by.** Line 94; the fields are read in `eta_of` and, for the comparison keys, at line 355.

**Open.** Nothing.

## `CellBlock.eta_of` (lines 132-135)

Exact. For two blocks a, b it gives η_low if a cap is set and max(|a|,|b|) is at most the block number of the cap, otherwise η. The result is symmetric in a, b and does not change if both signs change. Callers use: it is positive (section `_lengths`), and both leaves of a pair (a,b) take the same length. *The second is tested for every pair at `assembly/index_checks.py:1044-1047`, with the lengths written at line 462; positivity again at `assembly/index_checks.py:1031`.* Used at lines 139, 162 and 462.

## `CellBlock.yg` (lines 137-145)

**Assumes.**
- σ_d, γ_d are finite, not negative, and 0 or at least about 10⁻⁹⁰. *Caller: `__init__`, from `cell_suprema`.*
- The length function is positive. *Callers: section `_lengths`; the call at line 355 passes the constant η.*
- K9² ≥ 9/8. *Test in fractions: `checks/clauses.py:681` with `checks/clauses.py:794-796`.*
- At most 32 terms are not 0. *Test: `cells/suprema.py:117` (at most 16 values of |d|).*
- Python's own sum of these terms has at most the error counted under Why, and the rerun can be compared with the numbers here. *Specification: `Assumptions.md`, section 8, L10.* For the own block the exact test named under Concludes makes both unnecessary.
- Products do not underflow or overflow. *Later test: the rerun forms these products at `checks/underflow.py:137-140`. Those with η are not the same doubles, but equal up to a factor 1 ± 2⁻²¹ (top of the page). So their range follows from the limits 10⁻¹⁰⁰ and 10¹⁰⁰ at `checks/side_conditions.py:616-622`, not from `checks/underflow.py:206` alone.*

**Concludes.** One output, a list of three doubles. For the given shifts d (all shifts if none are given) with |l+d| ≤ top:
- y₀ ≥ Σ σ_|d|, y₁ ≥ (3/√8) Σ γ_|d| η(l,l+d), y₂ ≥ (3/√8) Σ γ_|d| / η(l,l+d).
- Without such shifts the three numbers are 0.

For l = L and all shifts the three inequalities are tested later in fractions, whatever the rounding was: `assembly/index_checks.py:1036-1042`, demanded at `count/count.py:62`. There 8y² ≥ 9(sum)² replaces the root; a value ∞ or not a number gives no fraction, and the program stops. Of these numbers only those with l = L reach the matrix, since `cells/cell_form.py:540` skips the modes of other blocks. If the block has ports and a shift is longer than their reach, the matrix does not use them but the total of `yg_split`; then the book still holds the numbers of `yg`, and the exact test that counts is the one inside `yg_split`. If a cap is set and the call comes from the comparison keys (line 355), nothing is claimed; no certified matrix uses it.

**Computes.** y₀ = RN(UP·S₀), y₁ = RN(UP·S₁), y₂ = RN(UP·S₂). S₀, S₁, S₂ are the rounded sums of σ, of RN(RN(K9·γ)·η) and of RN(RN(K9·γ)/η).

**Why.** All terms are ≥ 0. Two roundings for each term, at most 31 for the sum and one at the end lose at most the factor (1−u)³⁴. UP is about 1+9007u and is larger than the loss. For the own block an exact test gives the claim without this count.

**Used by.** Lines 151, 152, 223 (proposal), 355, 359, 443. The values enter the matrix at `cells/cell_form.py:434-435`, subtracted at `cells/cell_form.py:551-553` and `cells/cell_form.py:591-593`.

**Open.** Nothing.

## `CellBlock.yg_split` (lines 147-156)

**Assumes.**
- The lengths and suprema depend only on the cell and the block l, not on the call. *They are set once in `__init__`; so one verdict for each l is enough.*
- γ_d ≥ 0, and the length function is ≥ 0; the Lean theorem asks for both. *As in section `yg`: from `cell_suprema` and section `_lengths`.*
- The rule that calls a pair of blocks near is the one that the matrix uses. *`cells/leaf_setup.py:252-256` here; `cells/cell_form.py:1400-1404` with the numbers from `cells/columns.py:308-309` there. Both read the same options. That all runs with ports have equal numbers is tested at `assembly/index_checks.py:756-760`, `assembly/index_checks.py:995` and `checks/mode_rule.py:70`.*

**Concludes.** Two lists of three doubles, total and near, all finite, near ≥ 0. Writing s for the exact sums of section `yg` over near and over far shifts: near bounds s(near), and the exact difference total − near bounds s(far). So total bounds the sum over all shifts. If the test fails there is no result.

**Computes.** near = `yg` over the near shifts, total = RN(RN(near+far)·(1+2⁻⁵⁰)).

**Why.** The claim is the statement that `split_bounds_sums` tests; its verdict is demanded at line 155.

**Used by.** Line 357 (total) and line 384 (near). Then total is subtracted as in `yg`, and near is used for the products with port columns at `cells/cell_form.py:436-439`, `cells/cell_form.py:574-578`, `cells/cell_form.py:643-647`.

**Open.** Nothing.

## `CellBlock.split_bounds_sums` (lines 158-178)

Exact: whole computation in fractions of the given doubles. It returns true only if all six numbers are finite, near ≥ 0, and for both y = near and y = total − near (exact difference) with the exact sums s of the matching shifts: y₀ ≥ s₀, y₁ ≥ 0, y₂ ≥ 0, 8y₁² ≥ 9s₁², 8y₂² ≥ 9s₂². So y₁ ≥ (3/√8)s₁ and y₂ ≥ (3/√8)s₂. The sums run over the shifts with |l+d| ≤ top. Assumptions: lengths positive (section `_lengths`), so no division by 0. An entry that is ∞ or not a number gives false at line 160. The callers use exactly this meaning of "true". Used at line 154.

## `CellBlock._groups` (lines 188-217)

**Assumes.**
- own > 0 and beta[d] > 0, equal in all leaves of the cell. *Test in fractions: `assembly/index_checks.py:960-964`.*
- The harmonics are symmetric. *Test: `assembly/index_checks.py:283`.*

**Concludes.** One output, a table of functions; the field `share` is set to one of them.
- share(s,g), for a source mode s and a block g, is an exact fraction ≥ 0. For fixed s the shares over all blocks add up to exactly 1, or all are 0 if no resolved block sees s.
- share(s,g) does not change if s and g both change sign, because beta[d] = beta[−d] and the harmonics are symmetric. So the leaf of block −g, which is the mirror image of that of g, has the right shares too.
- share(s,g) does not depend on L. So the leaves of all blocks split the cost of s in the same way. *The shares used are compared with this rule at `assembly/index_checks.py:966-986`.*
- share(s,g) = 0 only if no resolved mode of block g is coupled with s.
- own block = L; each block is its own group; the switch for columns on band modes is off.
- The total share of s is the sum over the blocks that see it. A rule named `designated` is stored and never read.
- `upsilon`, see the table at the end: never read in a certified run.

**Computes.** Block g = l_s + d sees s = (n_s,l_s) if d is 0 or a shift, |g| ≤ top, and some harmonic (a,d) has |n_s+a| ≤ J. Let p₀ = own and p_d = beta[d]. Then share(s,g) = p_d / Σ p_e, sum over all e for which l_s+e sees s; 0 if g does not see s. All in fractions, no rounding.

**Why.** Every p is positive, so the sum in the denominator is positive as soon as one block sees s, and the quotients add up to 1. If s is coupled with a mode (n,g), then (n−n_s, g−l_s) or its negative is a harmonic; by symmetry both are, so g sees s.

**Used by.** Line 95. Shares are read at `cells/cell_form.py:1032-1034`, `cells/cell_form.py:1321`, `cells/cell_form.py:1398`, `cells/band_closing.py:164-173`, `cells/block_leaves.py:117`, `cells/block_leaves.py:146-149`, `cells/block_leaves.py:170-183`, `cells/block_leaves.py:349`, and lines 425-427.

**Open.** Nothing.

## `CellBlock.start_degree` (lines 251-265)

**Assumes.**
- r₂ > r₁ and the degree in the options is at least 1; the 32-bit value is not 0. *Tests: `cells/charges.py:224` (ell > 0), `checks/underflow.py:119` with `checks/underflow.py:174-181`.*
- The store that is handed in belongs to one set of options. *Callers: `cells/block_leaves.py:243` and `cells/block_zero.py:393` pass the store of the setup (`cells/leaf_setup.py:272`); a setup has one set of options.*

**Concludes.** No returned value. Fields:
- Q, the degree of the cell. ell > 0, a free length: the 32-bit number next to (r₂−r₁)/2/√(q(q+1)), where q is the degree of the *options*, not of the cell. It must be the same number wherever a product is split with it: *it is compared at `cells/charges.py:315` and `cells/charges.py:369`; `cells/suprema_stage.py:69-70` uses the same formula with an option that all runs share (`count/count.py:108`); all blocks of a cell agree by `assembly/index_checks.py:943-944`.*
- the bound for lowering: the smaller of the option and top. The default −1 means that nothing is lowered.
- the store of lowered numbers for (K, Q); entries of other cells are deleted from the shared store; two empty stores for this object.
- five default weights, exact fractions, used only in proposals.
- if there are shifts, the function `band_weight` is added to the table of `_groups`.

**Computes.** One rounded number, ell; the rest is copied. No error of ell has to be counted, since the rounded number is the length.

**Why.** *The length.* r₂ > r₁ are doubles, so RN(r₂−r₁) > 0: a difference of two different doubles is never rounded to 0. With q ≥ 1 the root is ≥ 1 and finite. The two quotients and `binary32` give a number ≥ 0; that it is > 0 and finite is shown by the tests named above and in the table at `binary32` (page `cells/leaf_setup.md`). The formula reads only the box of the cell and the degree of the options. Both are the same for all blocks, so each block gets the same bits (`binary32`, conclusion 2). The other two places are `cells/charges.py:188`, whose result is compared with ell at the lines named above, and `cells/suprema_stage.py:69-70`.
*The store.* Line 259 takes the entry with the key (K, Q), or puts an empty table there. Lines 260-261 then delete exactly the entries whose cell is not K. So the entry of (K, Q) stays, and `lower` finds in it only numbers that were made for K, Q and this set of options.
*The rest.* `_k0` and `_bands` are new empty tables. The lowering bound is a minimum of two whole numbers. If the option is −1, then abs(l) > −1 for every l, and `lower` gives back the own numbers at its first line. The five weights are formed from fractions of the options without rounding. The table of `_groups` exists exactly if there are shifts (:95), and this is the condition at :264. ∎

**Used by.** `cells/block_leaves.py:243`, `cells/block_zero.py:393`.

**Open.** Nothing.

## `CellBlock.weights_of_band` (lines 267-272)

**Assumes.**
- The five weights of the mode are at most the entries of the weight table for the cell, the mode and each block of the run up to the last block of the cell. *Contract of `weights`, page `cells/leaf_setup.md`, conclusion 2.*
- These entries lie below the true weights h°, e°, a_ω°, a_s°, a_v° of the form. *Page `weights/tail.md`, `tail_tests`, conclusion 1 (tested at `weights/tail.py:415-425`).* **For a_ω and a_s this holds only for the two together:** with T₂ and T₃ the entries for a_ω and a_s, T₂ ≥ 0 and T₃ ≤ a_s° + 2·min(a_ω° − T₂, 0). This is (H2) of `Common/CellForm.md`, and it is all that the leaves need. It stays true when the entries are lowered to a smaller number ≥ 0 for T₂ and to any smaller number for the others.
- The constants C are upper bounds. *`__init__`.*
- The three charges of the band mode are upper bounds. *Contract of `band_charges`, page `cells/charges.md`; same ell tested at `cells/charges.py:369`.*
- |n|·m ≥ 2. *Callers: n is a band mode, so |n| > J ≥ 0; m = 19 by `checks/clauses.py:345-349`, where m is the number of the cell list (`count/count.py:246`).*
- No underflow or overflow. *Test: the rerun calls the same function on all these modes, `checks/underflow.py:170`; range demanded at `checks/underflow.py:206` and `checks/underflow_stage.py:42`. No η and no sum of several numbers by Python's `sum` enters, so the doubles are the same under L10 (top of the page).*

**Concludes.** One output: nothing (None), or a pair (Λ_s, None) with 0 < Λ_s ≤ W. W is the exact number of `band_weights` (page `cells/budgets.md`), formed with the five weights and the three charges. That W may be used for the band mode is shown in `Common/CellForm.md`, step 9. The second entry None says that the velocity needs no weight of its own. Also Λ_s < 10¹¹², which `cells/cell_form.py:781-787` needs for its quotients 1/Λ_s: the range test makes the product 10⁻¹¹·(gain + cost) of `cells/budgets.py:145` with the same numbers, `checks/side_conditions.py:616-622` demands that no product is above 10¹⁰⁰, and Λ_s is at most the gain. The branch |n|·m < 2, with two numbers, is not taken. An entry that is not a number does not pass: `cells/budgets.py:25` refuses it, and a result that is not a number fails the test "> 0" at `cells/budgets.py:146`.

**Computes.** Each exact weight w is rounded to a double and lowered to RN(w) − 10⁻¹⁵|w| (rounded); then `band_weights` with k = n·m.

**Why.** Lowering takes off more than the rounding added: 10⁻¹⁵ is about 9u, and three roundings lose at most 4u. The bound falls when a weight falls or a constant or charge grows. Then the contract of `band_weights` applies.

**Used by.** Lines 275 and 280.

**Open.** Nothing.

## `CellBlock.band` (lines 283-286)

**Assumes.** The mode is a band mode with |l| ≤ top. *Callers: `band_of` selects them; `band_weight` tests it at line 297; `free_data_table` takes the list made by `band_of`.* Contracts of `weights_of_band` and `lower`.

**Concludes.** One table for each mode: its n and l, Λ_s with 0 < Λ_s ≤ W (W as in `weights_of_band`), and Λ_v = None. If no weight exists, the test at line 276 fails and there is no result. The table is kept in a store of this object and is not changed later by any reader. Λ_s depends only on the cell, the mode and options that all runs share, and it is the same for (−n,−l). So the leaves of all blocks subtract with the same number.

**Computes.** The pair of `weights_of_band`, then the least value over ±n and all |t| ≤ the bound for lowering, by `lower`. The parts `_band_own` (with the test) and `_band_or_none` (without) only rename the pair.

**Why.** The own number is right by `weights_of_band`; `lower` only makes it smaller and keeps it positive. A smaller weight subtracts more in the form, since it enters as −1/Λ_s.

**Used by.** Lines 297, 398, 456; then `cells/cell_form.py:781-787`, `cells/band_closing.py:73-197`, `cells/block_leaves.py:143`, `cells/block_leaves.py:163-168`.

**Open.** Nothing.

## `CellBlock.lower` (lines 299-310)

**Assumes.**
- The function handed in gives, for (±n,t), the numbers of that mode or nothing. *Callers: line 285 passes `_band_or_none`, line 341 passes `budgets_of`.*
- The mode itself has numbers, and the named ones are positive (Λ_v of a band mode is None). *Callers: lines 276 and 352 test that they exist before the call.* So the list of candidates is never empty. *Positive: for the band, `weights_of_band`. For the budgets, conclusion 3 of `tail_budgets` (page `cells/budgets.md`): β_s, λ_s, β_v, λ_v are > 0 if their shares are > 0, and these are tested at `checks/mode_rule.py:24` and `checks/clauses.py:835-838`.*

**Concludes.** One output, a table; the table handed in is not changed; the store gets a new entry.
- If |l| is larger than the bound for lowering, the own table is returned and nothing is tested. Positivity then comes from the second assumption.
- Otherwise only the named keys change. For each of them the new value v satisfies 0 < v ≤ own, or both are 0, or both are None (part `lowered_within`, demanded at line 309). A new value that is not a number fails the test. If the entry of another mode is not a number, the minimum can pass over it; the claim about the own number stays true.
- A candidate (±n,t) without numbers is left out of the minimum. This does no harm: the claim is only about the own number, which is in the list. For budgets it does not happen in a passed run: each mode of the list is resolved, up to sign it is an own mode of the leaf of its block, and there line 352 demands budgets.
- The new values depend only on cell, degree, |n| and the keys, not on L. So equal modes of low blocks get equal numbers.

**Computes.** The minimum, for each key, over both signs of n and all |t| ≤ the bound for which numbers exist. Exact comparisons of doubles.

**Why.** The mode (n,l) is itself one of the candidates, so the minimum is at most the own value, and the test confirms it.
*A failed test.* If a test fails inside `CellLeaves.data`, the failure is caught at `cells/block_leaves.py:249`, and `reset_after_fault` is not called there. This is harmless for three reasons. `data` calls no kernel: it works with Python numbers, NumPy and tables on the host, so no bit of the fault word can come from it. Of the failed call only stores remain (this one, weights, free numbers); each entry is complete, is a function of the cell alone, and is tested again at every use. The block is marked as failed (`cells/block_leaves.py:267-268`), and `count/leaf_stage.py:87` stops the stage if any cell failed.

**Used by.** Lines 285 and 341.

**Open.** Nothing.

## `CellBlock.charges` (lines 318-322)

Short contract, because `_mode` rests on it.

**Assumes.** (n,l) is resolved. *Callers: line 351; line 325 with |t| ≤ top.* The options of the runs are equal outside nine named ones (*`count/count.py:108`*); none of the nine enters here.

**Concludes.** The result of `mode_charges` (page `cells/charges.md`): a table of budgets, or None, and a new table of charges that the caller may change. If there is a table, then for the doubles of this very leaf, on any machine (*page `cells/budgets.md`, `tail_budgets`, conclusions 1 to 4*):
- A_ω, A_s, A_v are at least the three maxima of conclusion 1 there, formed with the weights lowered by the charges;
- e·Λ ≥ A_s + 2·max(0, M(λ − a_ω″) − e_ω·Λ_ω) + β_s + λ_s + γ_s + a_vK/Λ_v. Here e, e_ω are the lowered weights and a_ω″ is the weight a_ω lowered by the charges of `mode_charges`, conclusion 2; M is the maximum of page `cells/budgets.md`;
- a_vK ≥ max(0, A_v + β_v + λ_v + γ_v), and β_s, β_v, λ_s, λ_v > 0, γ_s ≥ 0. (Positive because the shares are, see `lower`. γ_s is a divisor only where hold columns are; there its share is positive by `checks/clauses.py:841-844`.)

Here Λ, Λ_ω, Λ_v are the exact eigenvalue bounds of the cell. This is (H7) of `Common/CellForm.md`, and the leaves need no more. That a table exists for each own mode is the test at line 352.

*A stronger form that is not used.* The clause `m2Exact` (`checks/side_conditions.py:648-651`) tests the first line in fractions with A_ω in place of M(λ − a_ω″). It forms the numbers again in another process. They are the doubles of the leaf only if library and kind of machine are the same (`Assumptions.md`, section 8, L10) and the data files were not changed.

**Computes.** A call. The row weight handed over is a 32-bit number and only makes another free number.

**Why.** The two contracts. *Mirror image:* the result for (−n,−l) is that for (n,l). The weights are those of (−n,−l) (`cells/leaf_setup.py:213-214`), and otherwise only |n|, |l| and |2l′−n| for the blocks l′ of the run enter (page `cells/charges.md`, `mode_charges`, conclusion 3).

**Used by.** Lines 325 and 351.

**Open.** Nothing.

## `CellBlock.k0_numbers` (lines 328-336)

The numbers are a proposal: any matrix K₀ is allowed. But two other functions use one property, so it gets a short contract.

**Assumes.** `start_degree` was called before. *Callers: line 369, reached only through `mode`; `cells/block_leaves.py:243`, `cells/block_zero.py:393`.*

**Concludes.** One output, a table; the store of this object may get a new entry. The table depends only on the cell and |n|, not on the block and not on the sign of n: the five default weights, the budgets a_vK, A_ω, A_s, A_v that belong to them (all 0 if there is no room), and a flag that says whether there was room. All options that enter (c, w₀, θ, the shares, the degree) are equal in all runs (`count/count.py:108`). Nothing is claimed about the size of the numbers.

**Computes.** One call of `tail_budgets` with the default weights of `start_degree`, lowered, for k = n·m and the first list of shares.

**Why.** `tail_budgets` reads k only through |k|, and the store is addressed by |n|.

**Used by.** Line 369. The property is used by `K0_for` (`cells/cell_form.py:317-351`: mirror image) and by `class_key` (`cells/block_leaves.py:105-128`, which leaves this table out of its key).

**Open.** Nothing.

## `CellBlock.mode` (lines 338-346)

**Assumes.**
- (n,l) is resolved. *Callers: `cells/block_leaves.py:245`, `cells/block_zero.py:400-401`, line 455.*
- 0 ≤ δ < c, where δ is the amount by which the option raises c, and the end of the program counts it: the theorem uses c − max δ. *Tests: `cells/leaf_setup.py:182`, `assembly/index_checks.py:719-731`, `assembly/index_checks.py:1074`, `count/count.py:75-80`, `final.py:223-225`.*
- w₀ > 0. *Test: `final.py:517`.*
- Two processes, also on two machines, get the same bits. `hypot`: with the same C library (*specification*: `Assumptions.md`, section 8, L10; source of the GNU C library). Powers with a real exponent: that library has several versions of `pow` and chooses by the processor. *Fact of the certified run: one container image, so one C library, and all machines have the same model of processor, with FMA and AVX2; for another run look at it again* (`Assumptions.md`, section 8, L10; [Sources.md](../Common/Sources.md#l10)). No line of the program tests it.

**Concludes.** One table with all numbers of `_mode`, with these changes:
- λ_s, λ_v, β_s, β_v are replaced by the numbers of `lower`: positive and not larger. The inequalities of `charges` stay true, because these four stand only on the side that must be small.
- If the call is not for a comparison key, δ ≠ 0 and |l| ≤ the last raised block: e becomes e + δ and a_s becomes a_s + δ·w₀, exactly, as fractions. The unraised numbers are kept as base of the closing matrix (a proposal). The budgets stay valid, because e and a_s only grow.
- Otherwise e and a_s are those of `_mode`.
- *Mirror image.* The table of (−n,−l) is that of (n,l), with ω and the reference frequency of opposite sign. This holds for e, e_ω, a_ω, a_s, a_v, x_ω, x_s, x_v, υ, τ, the nine budgets, the numbers for K₀ and the base of the closing matrix, in doubles and fractions, bit for bit. Only y₀, y₁, y₂ (and the near part) can differ in the last digits, because for −l the terms are added in the opposite order. Both versions satisfy the inequalities of `yg`. This does no harm. The y of a mode is used only by the leaf of its own block; the leaf of −l is not computed, so for it one may take the y of l. (The keys of the modes contain y. If a pair (n,l), (−n,−l) had different digits there, `assembly/index_checks.py:1240-1243` would stop the run; no wrong result can follow.)
- *One number for all leaves.* The leaf of block l pays with the budgets λ_s, λ_v, β_s, β_v of the mode (n,l), and the leaves of other blocks divide by them. So all leaves must have the same numbers. They have: the budgets are values of one function of the cell, the mode, the data files and the options for c, w₀, θ, the degree, the runs, the shares and the bound for lowering. All these options are equal in all runs (`count/count.py:108`; the nine options that may differ, `count/count.py:23`, are not among them). Equal bits in two processes need the same library and the same kind of machine, see Assumes. For (−n,−l) the numbers are the same, by the item before. The nine options can only change the raise, η, the text of the closing numbers, the reach of the ports and τ; the raise, η, the text, the reach and τ are compared as numbers or texts at `assembly/index_checks.py:1074`, `assembly/index_checks.py:1046`, `assembly/index_checks.py:1053`, `assembly/index_checks.py:993-995` and `assembly/index_checks.py:1078`.

**Computes.** Two sums of fractions and comparisons of doubles; no rounding.

**Why.** *Mirror image.* The weights: `cells/leaf_setup.py:213-214`. Budgets and charges: section `charges`. The added terms at lines 360-368, the choice of the shares and the row weight read only |l|. `lower` stores its minimum under |n| and asks for |l| only. `k0_numbers` depends on |n|. The run of −l is the mirrored run of l (`cells/leaf_setup.py:205-209`), so at lines 370-376 the number l_r changes its sign, and 2l_r − n and 2l − n do too. The raise asks for |l| and adds the same amounts. In `yg` the shift d for l and −d for −l give the same term, since σ and γ depend on |d| and the length does not change when both signs change; the list of shifts is sorted, so the order of the terms is reversed. *Lowered numbers:* contract of `lower`; the four stand in the inequalities of `charges` only where a smaller number helps (`Common/CellForm.md`, section 8, item 1). *Raised numbers:* the same section, item 2. *One number for all leaves:* the reasons stand in that conclusion.
*Why the bits must be equal.* If one leaf has λ·t² with λ = 1 and the other −2tv + v²/λ′ with λ′ = 1+2u, then for t = v the sum is about −2u·v² and not ≥ 0. The keys of the numbers of each mode would differ, and `assembly/index_checks.py:1240-1243` would stop the run, except for two equal keys of 64 bits. The sum of the leaves over the blocks relies on it ((H11) of `Common/CellForm.md`).

**Used by.** `cells/block_leaves.py:245`, `cells/block_zero.py:400-401`, line 455 (comparison keys, without raise). The mirror image is used in `Common/CellForm.md`, section 8, item 3, and by `closing_inverse` (`cells/band_closing.py:312-329`). That function turns a mode with (source block, l) < (0,0) into (−n,−l) and changes the signs of n, l, ω and the reference frequency only. Of the other numbers it reads the six weights e, e_ω, a_vK, A_ω, A_s, A_v or their base, and none of the y. The coefficients of the closing matrix contain a y₀, but `closing_terms` forms it anew, and it is asked only after the signs are changed (`cells/band_closing.py:320`). So both calls get the same coefficients. So a mode and its mirror image give the same matrix there. The values enter the matrix at `cells/cell_form.py:417-450`, `cells/cell_form.py:477-490`, `cells/cell_form.py:549-561`, `cells/cell_form.py:585-593`, `cells/cell_form.py:777-778`, `cells/cell_form.py:1032-1034`, `cells/cell_form.py:1097`, `cells/cell_form.py:1130-1131`.

**Open.** Nothing.

## `CellBlock._mode` (lines 348-387)

**Assumes.**
- Budgets exist. *Test: line 352; without them there is no result.*
- The weights of the mode lie below the true weights of the form, for a_ω and a_s only for the two together. *Two suppliers, as in `weights_of_band`: contract of `weights`, page `cells/leaf_setup.md`, and `tail_tests`, conclusion 1, page `weights/tail.md`.*
- The charges a_ω, a_s, a_v (lowered) and x_ω, x_s, x_v, υ (raised) are right. *Contract of `mode_charges`, page `cells/charges.md`.*
- The factors β and υ₀ of the mode rule are positive, and the same numbers are used for the other half of each square. *Positive: `checks/mode_rule.py:59`. Same: `cells/suprema_stage.py:114-115` and this function read the same table of the data.*
- e_ω ≥ 0 before it is cut at 0. *Test: `checks/mode_rule.py:52`.*
- No underflow or overflow in the added terms. *Test: the rerun, `checks/underflow.py:141-146`, forms the same products and 1/υ₀ (not |D|/υ₀, whose range follows from that of 1/υ₀ since 1 ≤ |D| ≤ 100), range demanded at `checks/underflow.py:206` and `checks/underflow_stage.py:42`. It repeats the formulas; it does not call this function. No η enters these terms, so they are the same doubles under L10. The charge υ to which one of them is added agrees only up to a factor 1 ± 2⁻²¹, and its range needs the sharper limits (top of the page).*
- |D| ≤ 100. *Data checks: |l| ≤ 100 for every label (`defect/ranges.py:80`, `models/stage.py:209-221`, `count/models_check.py`), by reading.*

**Concludes.** One table; no field of the object changes, except stores. The entries:
- e, e_ω: exact fractions, the weights themselves. The budgets were made with slightly smaller doubles, which is safe.
- a_ω, a_s, a_v: at most the weights of `weights` minus their charges (`mode_charges`, conclusion 2). **They are not one by one lower bounds of a_ω° and a_s° minus the charges.** Only the two together are: a_ω°|ω|² + a_s°|s|² ≥ T_ω|ω|² + T_s|s|² with the weights T_ω, T_s taken here ((H2) of `Common/CellForm.md`). a_v is a lower bound by itself.
- y₀, y₁, y₂: bounds as in `yg`. If the block has ports and a shift is longer than the reach of the ports, the total of `yg_split`; then its near part is given too. Only for comparison keys with a cap set are they made with the uncapped length; these never enter the matrix.
- x_ω, x_s, x_v, υ: charges of the coupling with error terms and with blocks beyond top. Let D be the shifts d > 0 with |l|+d > top. The charges are at least those of `mode_charges` plus Σ_D β·S_d, Σ_D ½β·κ_d·G_d·ell, Σ_D ½β·κ_d·G_d/ell and |D|/υ₀. S_d, G_d, κ_d are the numbers of `cell_suprema` for the shift d.
- ω = a·m·(2l−n), an exact fraction, with a and m of the cell list, compared with those of the error bounds at `count/count.py:129`.
- τ: a 32-bit number, a free number. *0 < τ ≤ the allowed bound, and equal in all leaves of the cell for ±l: `assembly/index_checks.py:1077-1078`.*
- the nine budgets of `charges`: a_vK, λ_s, λ_v, A_ω, A_s, A_v, β_s, β_v, γ_s.
- for proposals only: the reference frequency, the base of the closing matrix, the numbers for K₀. The flag "has rows" is always on.

*Ports without a shift stop the run.* The case does not arise: the ports of a cell are read only if its list of shifts is not empty (`cells/columns.py:66`), and that list is the one of the field (`assembly/index_checks.py:283-286`). If it did arise, there would be no result: line 353 asks for the largest element of an empty list. This error of Python is not among those that `cells/block_leaves.py:36` names, so nobody catches it. (An object without ports has "none" there, since `column_data` returns nothing if no port reaches the block.) So in every leaf that exists, ports occur only with at least one shift, that is with groups. `_own_and_cross_potentials` and `row_terms` (page `cells/cell_form.md`) use this.

**Computes.** Each charge x ← RN(RN(x + T)·UP), where T is the rounded sum of the products above. Without a shift in D the charges are unchanged.

**Why.** All terms are ≥ 0. A term has at most five roundings, at most 16 terms of a sum are not 0 (adding 0 is exact), then one addition: a loss of about 40u at most against 9007u in UP. The other half of each square, with 1/β and 2υ₀, is charged to the modes beyond top at `cells/suprema_stage.py:75-79`, with the same ell. One charge for each d > 0 is enough, also if both l+d and l−d lie beyond top: S_d, G_d, W_d, O_d bound the real field made of both signs of d (`Common/CellForm.md`, step 10).

**In Lean.** `CellBlock._mode.contract` (`cells/LeafMode.lean`). It covers one step, lines 360-368: each of the four charges is raised by at least the sum over D, and without a shift in D nothing changes. Which shifts are in D and the rest of the table are not in Lean. Assumptions:
- S_d, G_d, κ_d are finite and ≥ 0; β, υ₀, ell are finite and > 0.
- D has at most 2000 entries. *At most 100, see above.*
- The four old charges are finite, ≥ 0 and at most 10³⁰⁵. *Contract of `mode_charges`; the size is `RemainderCharges.mode_charges.le_1e305` (`cells/ChargeSizes.lean`). The theorems are not joined in Lean.*
- No product or quotient of lines 363-365 underflows or overflows, nor 1/υ₀. *The rerun.* The statement also asks that the additions of the three sums stay finite; no line tests this, it follows by hand from the number of terms.
- The facts about the library called `OutsideFactsV5`. The proof does not use them; they only stand in the statement.

The written example has an empty list D.

**Used by.** Line 341.

**Open.** Nothing.

## `CellBlock.band_of` (lines 391-398)

Exact on sets, and the numbers by `band`. For a list of n it gives, in sorted order and each once, the band modes (n′,l′), |n′| > J, |l′| ≤ top, that differ from some (n,L) by a harmonic of either sign, each with its table from `band`. On an uncoupled cell the list is empty, because all harmonics have a = 0. Assumptions: harmonics symmetric (`assembly/index_checks.py:283`), a weight exists for each (line 276). Callers use that no band mode that touches block L is missing, since a missing one would be a cost that nobody pays. *This is tested by an independent formation of the set: `assembly/index_checks.py:165-180`, `assembly/index_checks.py:1056-1064`.* Modes with |l′| > top are not in the list; they are paid by the terms over D in `_mode`. Used at `cells/block_leaves.py:244` and `cells/block_zero.py:398`.

## `CellBlock.hold_columns` (lines 400-409)

Exact, a selection. If the cell has hold columns in the own block for one of the given n, it returns their number k, the largest polynomial degree found in *all* parts of the cell, and the three tables restricted to modes (n,L) with n in the list; otherwise nothing. The data themselves are not changed. Callers use that no part of the own block is left out, and that the degree fits all parts. *All parts have one degree and the right size: data check `holds/columns.py:34-45`, demanded at `holds/columns.py:76`.* *That the parts lie on resolved modes is tested at `cells/columns.py:117`.* Used at `cells/block_leaves.py:246` and `cells/block_zero.py:404`.

## `CellBlock.tag` (lines 411-415)

Short contract, because `check_summaries_data_key` (`assembly/index_checks.py:936-946`) names this function as supplier.

**Assumes.** `start_degree` was called before. *Callers: `cells/block_leaves.py:247`, `cells/block_zero.py:425`.*

**Concludes.** One output, the *data key* of the cell: 64 bits of a hash of a text. The text holds
- the field constants C (among them λ, g₀, g₁, κ), the triples (σ_d, γ_d, w_d) for all shifts, the five numbers for each d > 0;
- top, the shares beta, ell, the row factor, J, the degree;
- the numbers of the error bounds as `numbers_used` gives them without the hold columns (page `cells/charges.md`): the bounds, the long part, and the free numbers, among them υ and L.

These are the objects that the leaf uses, not copies made in another way. Equal data give equal keys. The converse is not certain.

*Not in the key*, although all blocks must have the same: the box, θ_B, the factors β and υ₀ of the mode rule, the lengths η, m, q, the weights; and of the error bounds those of the hold columns (e_b, e_X, x_D, υ_b, γ_o, γ_T, γ_D, l_b). *Other suppliers:* θ_B is an option, equal in all runs (`count/count.py:108`); η is compared at `assembly/index_checks.py:1044-1047`; the numbers of the hold columns have a key of their own (`free_data_table`), compared for the blocks up to the reach of the holds (`assembly/index_checks.py:1226-1229`); the others are read from the same data files.

**Computes.** A text and its hash. No rounding.

**Why.** Read off from the lines. *That the blocks have equal data does not rest on the key:* they compute them with the same function from the same files and shared options (`Assumptions.md`, section 8, N8; for doubles L10, as in `mode`).

**Used by.** `cells/block_leaves.py:247`, `cells/block_zero.py:425`; compared at `assembly/index_checks.py:936-946`.

**Open.** Nothing.

## `CellBlock.share_summary` (lines 417-444)

Exact. Without shifts it returns an empty table. Otherwise it first tests, in fractions, for every mode of the blocks of the leaf and every band mode: all shares over resolved blocks are ≥ 0 and add up to exactly 1, or they add up to 0 and the own share is 0 (line 427). Then it returns the different patterns of shares and which source has which; `yg` for the block L; the suprema; the closing numbers of each pair (L,L+d) in both orders, as text, where a pair (a,b) with (b,a) < (0,0) in the order of pairs is replaced by (−a,−b), by the same rule as in the matrix (`cells/band_closing.py:312-320`); the value 1 for each shift with |L+d| ≤ top; the reach of the ports. Assumption: the band modes are those of `band_of` (*callers `cells/block_leaves.py:248`, `cells/block_zero.py:426`*). The later tests read these numbers as the ones that made the matrix. This holds, since they come from the same functions with the same arguments, with one exception: if `yg_split` is used, the matrix has its total and not this `yg`; that total passes its own exact test. Used at line 458.

## `CellBlock.free_data_table` (lines 446-468)

Short contract: it supplies "the number in the book is the number in the matrix" to all tests in `assembly/index_checks.py`. For a leaf whose matrix is shared by several blocks (a class) this is meant for the numbers of its own modes; for the numbers of other modes the matrix may have smaller ones, see `class_key` and `merged` on the page `cells/block_leaves.md`.

**Assumes.** The band modes are those of `band_of`. *Callers: `cells/block_leaves.py:248`, `cells/block_zero.py:426`.* `start_degree` was called before. *Same callers, lines `cells/block_leaves.py:243`, `cells/block_zero.py:393`.*

**Concludes.** One table; nothing else changes, except stores. Its entries, renamed in `assembly/index_layout.py:41-77`, are the numbers used. Weights, τ and η are made a second time here, but by the same functions with the same arguments, so they are equal:
- harmonics, shifts, blocks, J, top, degree, ell, own and beta (as exact texts), the lengths η(L,L+d), τ for each block, the raise of c, the weights of every mode as text;
- the table of row weights as a text with only six digits for each weight. Equal texts do not show equal weights; the τ above are the doubles themselves;
- everything of `share_summary`;
- for each mode and band mode a key: 64 bits of a hash of its numbers, and one such key for the numbers of the error bounds with those of the hold columns. Left out are the names n and l, the frequencies, the numbers for K₀ and the near part of y (line 28). The numbers for K₀ depend only on the cell and |n|; the near part is used only by the leaf of the own block. Equal numbers give equal keys. The converse is not certain. It is not needed, see Why.
- The rule for the names of the closing matrices is the number 2 (line 454). It says: a matrix is named by (n, l, source block) with (source block, l) > (0,0) in the order of pairs, and a mode with (source block, l) < (0,0) is replaced by its mirror image. This is what `closing_inverse` does (`cells/band_closing.py:312-329`). The number is a constant of the program; `assembly/index_checks.py:1137-1139` reads it.
- The entries for the weights w_α, the port coefficients and the port sources are empty at the call from `cells/block_leaves.py:248` and are put in at `cells/block_leaves.py:350` from the finished matrix. For block 0 the call comes after the matrix is made and has them.

**Computes.** Copies. The keys of the modes are made without the raise of c and the cap of η, so that they agree in runs with different raises and caps.

**Why.** *The converse of the hash is not needed.* Take the numbers of a mode (n,l) one after the other.
- a_ω, a_s, a_v, x_ω, x_s, x_v, υ, y₀, y₁, y₂ are used only by the leaf of the own block l (`cells/cell_form.py:401-402` calls `_own_terms` for own modes only; :540 skips the others; υ at :1126-1131). So the sums over the shifts and υ need not agree with anything in another leaf. The same holds for γ_s: the hold columns belong to own modes only (`cells/cell_form.py:1080-1097`). (A y₀ also enters the coefficients of the closing matrices, formed anew at line 223. These matrices are the third item.)
- β_s, β_v, λ_s, λ_v and the band weight Λ_s are used by other leaves too. They are equal by the way they are made: sections `mode` and `band`.
- e, e_ω, a_vK, A_ω, A_s, A_v enter other leaves only through the closing matrices. K₀ is made from the numbers of `k0_numbers`. Both are free matrices, which must only be equal in the two leaves; they are compared by their own digests (`assembly/index_checks.py:1086-1148`). What is taken for granted there is `Audit/Common/Assumptions.md`, section 8, N27.
- τ, the shares and the lengths η are compared as numbers. The suprema are not: all blocks read them from the same file (`cells/leaf_setup.py:391-394`), and they stand in the data key (`tag`).
- The numbers of the error bounds are equal because all blocks read the same file with the same options.

*Runs with different options.* Only nine names may differ (`count/count.py:23, 108`): raise of c (`dc`, `ldc`), reach of the ports (`dp3`, `lp3`), cap of η (`elc`), closing numbers (`p3r`, `pd3`), row weights (`tlo`), division of large cells (`lsp`). None of them enters β, λ, Λ_s or the shares: `charges` takes the nominal row weight, not that of the table. The raise is left out of the keys on purpose and compared as a text (`assembly/index_checks.py:1074`); with a cap the keys take the length η without the cap.

All this is equality of values of one function on the same files, so for doubles it carries L10 (section `mode`).

**Used by.** `cells/block_leaves.py:248`, `cells/block_zero.py:426`; tests `assembly/index_checks.py:905-1244`.

**Open.** Nothing.

## Other functions

| function | lines | what it is |
|---|---|---|
| `short_tag` | 31-33 | glue: 64 bits of a hash of a text, for comparison keys; also used at `cells/block_leaves.py:570` |
| `summary_tag` | 36-38 | glue: the same for a table without some entries |
| `lowered_within` | 41-49 | part of `CellBlock.lower`: its test |
| `CellBlock.resolved` | 109-110 | glue: true exactly if \|l\| ≤ top |
| `CellBlock.crossing` | 112-114 | glue: true exactly if \|l+d\| ≤ top; it does not look at l itself |
| `length` in `CellBlock._lengths` | 123-128 | part of it: the formula for η |
| `sums`, `bound` in `CellBlock.split_bounds_sums` | 164-170, 172-174 | parts of it: exact sums, exact comparison |
| `CellBlock.upsilon` | 180-184 | proposal, never read in a certified run: `cells/band_closing.py:304-309` asks for it only if the closing numbers are missing, and lines 106-107 always set them |
| `raw`, `reaches`, `seers`, `share`, `total_share` in `CellBlock._groups` | 191-192, 195-196, 199-200, 203-207, 209-210 | parts of it |
| `designated` in `CellBlock._groups` | 212-213 | never called |
| `CellBlock._closing_base` | 221-224 | proposal for a closing matrix; decided by `cells/band_closing.py:51` and `cells/band_closing.py:493-496`; the text of the numbers must agree in both leaves, `assembly/index_checks.py:1050-1053`; if w_d = 0 a division (`cells/closing.py:46`) stops the program, it gives no wrong result |
| `CellBlock._closing_capped` | 226-240 | proposal, same tests; it changes the numbers only if the option `closing_far` is set, \|a−b\| ≥ 3 and both blocks are below its limit. Its power 1/2 (:235, a Python float, C `pow`) is part of the proposal: any value is allowed, since the closing matrix is tested. Both leaves of a pair must get the same bits; `assembly/index_checks.py:1050-1053` compares them, and other bits would stop the run |
| `CellBlock.closing_terms` | 242-244 | proposal, same tests; adds two constants 0 and 1; `cells/band_closing.py:336` requires the 0 |
| `CellBlock.degree` | 248-249 | glue: the degree of the cell from a table |
| `CellBlock._band_own` | 274-277 | part of `CellBlock.band`, with the test that a weight exists |
| `CellBlock._band_or_none` | 279-281 | part of `CellBlock.band` |
| `CellBlock.band_weight` | 288-297 | proposal: a number for the closing matrix only (`cells/band_closing.py:22`); same tests |
| `CellBlock.shares_of` | 314-316 | glue: chooses one of two lists of the options; the same choice at `checks/side_conditions.py:418-419`; the lists are tested at `checks/mode_rule.py:60` and `checks/clauses.py:835-844` |
| `CellBlock.budgets_of` | 324-326 | part of `CellBlock.mode`: the nine budgets of a mode, or nothing |
