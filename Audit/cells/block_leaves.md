# cells/block_leaves.py

The quadratic form of the program is a sum over cells c and blocks l ≥ 0 (l is the second Fourier number). For one cell and one block this file makes the *leaf matrices*: Hermitian matrices that lie below the amount F of this cell and block.
F is the sum of ten terms 𝓔_l that the page of `cells/cell_form.py` defines (section `assemble`), with the true frequencies of block l. It depends on side unknowns x, extra columns e, inner unknowns ξ and y, and row multipliers v. The leaf depends on (x, e) only: the maximum over v and the minimum over ξ and y are taken here or in the functions called here. F is the formula 𝓔_l of `Audit/Common/CellForm.md`, section 4; v is called u there. That the 𝓔_l of all blocks together lie below the exact form of the cell is the theorem of that page, not of this one; what it is relative to stands at `CellLeaves.run`, Why.
Each leaf is a pair of arrays H, L of doubles and stands for the exact matrix H + L, read from the lower triangle. "M is below F" means z\*Mz ≤ F(z) for all z.
n runs from −J to J. In a *coupled* cell the values of n are joined and there is one leaf; otherwise there is one leaf for each n.
The matrices go through files to `count/tree_stage.py`, the lists of unknowns and the records to `assembly/index_checks.py`.

**Words used below.** u = 2⁻⁵³. "Encloses", *pair*, *leaf*, "later test" and the kinds of supplier are those of `Audit/Common/Words.md`. `Assumptions.md` means `Audit/Common/Assumptions.md`. A *mode* is a pair (n, l) with its list of numbers. For block l the modes (n, l) with |n| ≤ J are its *own* modes; all others it meets are *sources*. "Relative" means: l is replaced by its distance from the block. Line numbers without a file name belong to `cells/block_leaves.py`.

## `to_host` (lines 82-102)

This function only copies. It has a section because the files are written from its output.

**Assumes.**
- The arrays are complete when all work started before on the current stream of the card is done, and nobody changes them later. *Caller: `CellLeaves.run` (:385, :388, :432). It hands over fresh results on its one computing stream and uses them no more.*
- `side` is a stream that only this function uses. *Caller: made at :277.*
- A stream that waits for another starts only after the work given to that one before; an event is complete only after all work given to its stream before; memory marked with `record_stream` is not given away earlier; a copy that does not block is complete when a later event of the same stream is complete. *Specification: `Assumptions.md`, section 3 (streams and events) and section 8, L12 (b) and N1.* L12 (b) stands in the documents of PyTorch 2.9 (`torch.cuda.Event`) and of CUDA 13.0.1 (events): the event covers all earlier work of its stream, so also the copies ([links](../Common/Sources.md#l12)).

**Concludes.** Outputs: the list of host arrays, one event, and the list of buffers taken from the pool. Once the event is complete, each host array has the shape, the number type and the bits of its card array. Before that its content is undefined. This holds with and without a pool. A buffer belongs to the caller until it is given back.

**Computes.** No arithmetic. `side` waits for the current stream, then copies each array to pinned host memory or into a buffer of the pool (contiguous arrays of at most 2²⁸ bytes). The event is recorded after the last copy.

**Why.** The copies come after the computation, the event after the copies, all on `side`. The card memory is kept until `side` has passed the copies.

**Used by.** `CellLeaves.run` (:385, :388, :432). The reader of the host arrays is `_write_leaf`, which waits for the events (:806-807).

**Open.** Nothing.

## `class_key` (lines 105-128)

Two blocks of one cell with equal keys share one assembled form. No later test would notice a wrong sharing, so this is written like a contract.

**Assumes.**
- `d` is the complete description of block L made by `CellLeaves.data`. *Caller: `CellLeaves.run` (:266-270); a text is sorted out at :267.*
- The text form of doubles, fractions and whole numbers (`repr`) is different for different numbers of one type. *Specification: Python and NumPy (for doubles: `Assumptions.md`, section 6). Different types for one number would only give more classes.* This would be false for arrays of NumPy, whose text can leave out entries and digits. The tuple contains none: *its entries are the numbers made one by one at `cells/leaf_data.py:299-310, 338-387` (the pair at :384 only with ports) and `cells/charges.py:362-363`, the whole numbers n, l, the options, the coefficients of `closing_terms` and the numbers in `closing_key`.*
- The form reads nothing that depends on the block, except what stands under Concludes. *Contract of `cell_form` (`cells/cell_form.py:1523-1525`), its list "What the form reads", and of `closing_key` (`cells/band_closing.py:19-28`).* The comparison of that list with the key:
  - own modes: all numbers are in the key except four. The true frequency `omega` is put in later (:367, :393), and the form is made with 0 (test `cells/elimination.py:597-600`). `k0_base` depends only on the cell and |n| (`cells/leaf_data.py:328-336`). `omega_ref` and `closing_base` are read only by the closing matrices, whose key contains them (`cells/band_closing.py:19-28`). The number l itself enters the matrix only through distances of blocks and through the closing rule, whose values are in the key. "Has rows" is true for every mode (`cells/leaf_data.py:380`);
  - sources: read are n, relative l, beta_s, beta_v (`cells/cell_form.py:777-778, 798`), lam_s, lam_v (`cells/cell_form.py:1032, 1034`), Lam_s, Lam_v (`cells/cell_form.py:782-787`, `cells/band_closing.py:89, 149`) and the shares. The numbers are not in the key; `merged` replaces them by minima. With a port matrix the form also reads the numbers for K₀ of a source; but a block with ports is alone in its class (point 6);
  - field, box, m are those of the cell and the same for all blocks.

**Concludes.** Output: one text; nothing is changed. If the keys of blocks l and l' are equal, then
1. their lists of modes and of band sources have the same length, and entries at the same place have the same n and the same relative l;
2. their own modes have the same numbers, apart from the four named above;
3. at each place the number `Lam_v` is missing for both or for none;
4. for each source the share is positive for both or 0 for both, and all closing matrices have the same keys;
5. q, Q, theta_B and the relative list of neighbour blocks agree;
6. neither has hold columns or port columns, or l = l'. So a block with columns is alone in its class.

**Computes.** The text of the tuple of these data. No rounding.

**Why.** *One text, one tuple.* The text of a tuple or list shows brackets, commas and the texts of the entries, and names are in quotation marks. So it can be read back: equal texts mean tuples of the same shape with equal numbers at equal places (first and second assumption).
- *Point 6.* The last entry is L if there are hold or port columns, and "None" otherwise. So a block with columns has the key of no other block. For l = l' all points are trivial. **From here on no block has columns.** Then there are no extra modes (`cells/leaf_data.py:101-105`).
- *Point 5.* The third and the fourth entry are q, Q, theta_B and the list of the numbers b − L for the blocks b that are joined to L.
- *Point 1.* The list of modes runs through these blocks and, for each, through n = −J, …, J (`cells/block_leaves.py:245`). J belongs to the cell. So its length is (number of blocks)·(2J+1), equal by point 5. The first entry of the key has one item for each mode and then for each band source, so the lists of band sources are equally long, too. A mode of the own block gives an item with all its numbers by name, among them n and l − L = 0. Every other mode and each band source gives (n, l − L, truth value). An item of the first kind consists of pairs that begin with a name, one of the second kind begins with a number, so they cannot be mistaken for each other.
- *Point 2.* The item of an own mode holds each of its numbers with its name, sorted by name, except the four in line 35.
- *Point 3.* The truth value says whether `Lam_v` is there and is "None". The modes with |n| ≤ J have no such number and give "false" for each block. For band sources it is what point 3 claims.
- *Point 4.* If there are no shifts, there is one block and no source of another block, and the entry is "None". Otherwise the second entry has, for each mode and band source in the order of point 1, whether its share for L is > 0. Then it has the closing keys, for each mode in the same order: for an own mode one for each other joined block, for a mode of another block one for L. By points 1 and 5 both blocks run through the same places, so the keys at equal places belong to the same row and the same relative pair of blocks. ∎

*How much hangs on the third assumption.* Nothing in the program tests that the key contains every number that the form reads. A comparison of key and source found nothing missing. An error there would not be seen by any later test.

**Used by.** `CellLeaves.run` (:270). `merged` relies on points 1, 3 and 4, the reuse of the form on 2, 4, 5, 6.

**Open.** Nothing.

## `merged` (lines 131-150)

**Assumes.**
- All blocks of the list have the same `class_key`. *Caller: `CellLeaves.run` (:320-322), classes made at :270.*
- The six numbers lam_s, lam_v, beta_s, beta_v, Lam_s, Lam_v are > 0 and not "not a number", wherever they are present (Lam_v is missing for some band sources). *The numbers lam and beta: page `cells/leaf_data.md`, `charges` and `lower`, from conclusion 3 of `tail_budgets` (page `cells/budgets.md`), with the shares tested > 0 at `checks/mode_rule.py:24` and `checks/clauses.py:835-838`; the modes with l < 0 have the numbers of their mirror images (`mode` there). `checks/side_conditions.py:367` tests budgets that another process forms again, so it is only a second test. The numbers Lam: tests `cells/budgets.py:146, 151`. If a zero came through, the form would divide by the exact fraction 0, and Python stops.*
- In the form these six numbers and the shares of a source occur only in terms −|T|²/a, where a > 0 is one of the numbers times positive constants, with or without the share as a further factor, or with an upper bound in place of 1/a. *Contract of `cell_form`, "Several blocks with one form"; the lines are `cells/cell_form.py:777-787, 1032-1034`, `cells/band_closing.py:191-197`.*

**Concludes.** Output: a new description `d`; the given ones are not changed.
- With one block in the list, `d` is a copy of its description.
- With several blocks, L0 the first: own modes, closing rules, fields and options are those of L0. For each source each of the six numbers is the minimum over the class, and each share is the minimum over the class.
- For each block l of the class, the amount 𝓔 formed from `d` with the true frequencies of l is at most the amount F of block l.
- For each source the new shares over the blocks still add up to at most 1.

**Computes.** Minima of doubles and of exact fractions. A minimum is one of the numbers, so nothing is rounded. The part `share` (147-148) does this for one source when the form asks for it.

**Why.** By `class_key`, point 1, the entries with the same place i belong to the same relative source, so the minima are taken over the right numbers. Lowering a > 0 lowers −|T|²/a (`Audit/Common/CellForm.md`, section 8, item 1). All other terms are equal for the class by `class_key`. A sum of minima is at most the minimum of the sums, hence at most 1. If a share is 0 for one member, it is 0 for all, and the term is absent.

**Used by.** `CellLeaves.run` (:322).

**Open.** Nothing.

## `common_part` (lines 153-184)

The form is a sum A + B. Part A holds the terms of the field and of the sources and is expensive. One part A is made for all blocks without columns ("plain" blocks) of a cell.

**Assumes.**
- The blocks belong to one cell and have the same Q. *Caller: test :314.*
- They have no hold and no port columns. *Caller: :311; tested again at `cells/cell_form.py:1464`.*
- A source that occurs in several blocks has the same kind and the same `k0_base` in all. *Test :164-165; "not a number" would fail it.*
- No source is an own-list mode in one block and a band source in another. *Test :176.*
- The own modes are the same numbers n in the same order in each block. *Test `cells/cell_form.py:1468-1471`.*
- The six numbers are > 0. *As for `merged`.*
- Part A reads of an own mode only n, its `k0_base` and the six numbers. Of a source it reads n, relative l, the six numbers and the share. *Contract of `CellForm._part_A_signature` (`cells/cell_form.py:1430-1449`), "What part A reads".*

**Concludes.** Outputs: list of modes, list of band sources, sharing rule, and a table `used` that goes only into the record.
- The lists contain every relative source of every given block, each once, the own modes first and in the order of n.
- Each of the six numbers is the minimum over the blocks that have this source. The share is the smallest positive share, and 0 only if it is 0 in all of them.
- Part A made from these lists is at most part A of each given block.

If a test at :164 or :176 fails, the exception is not caught in this file. The whole unit stops, so no wrong part A can be used.

**Computes.** Unions and minima, all exact.

**Why.** Terms that are not negative squares are equal for all blocks. For a source that a block has, the common negative square is at least as large as its own. For a source that a block does not have, the common part has an extra term ≤ 0. So the common part is below each of them. That smaller numbers and additional sources are allowed in the theorem on the cell is item 1 of section 8 in `Audit/Common/CellForm.md`.

**Used by.** `CellLeaves.run` (:315, handed on at :331).

**Open.** Nothing.

## `CellLeaves.data` (lines 237-250)

This function is a call chain. It has a section because a failure is caught here (:249) without the cleaning that follows the other four catches.

**Assumes.** The block is resolved on the cell. *Test `cells/leaf_data.py:92`; it runs at :240, before the `try`, so its failure stops the unit.*

**Concludes.** Output: either the complete description of block l, or a text with the reason of the failure. In the second case nothing of the failed call is used later:
- the caller writes the text into its result and makes no class and no leaf for l (:267-268), and a cell with such a result fails the unit (`count/leaf_stage.py:87`);
- the half-made object is dropped;
- no work was started on the card. The call uses `cells/leaf_data.py`, `cells/columns.py`, `cells/leaf_setup.py`, `cells/budgets.py`, `cells/charges.py`, `cells/mode_weights.py`, `cells/closing.py` and the reader of the data. In these files only two functions use the card, and neither is called here: `cell_suprema` (`cells/leaf_data.py:52-67`; its only caller is `cells/suprema_stage.py:51`) and `port_matrices` (`cells/columns.py:301-349`; called later, at :336). So there is no report in the fault word and no doubtful card array, and the missing cleaning does no harm;
- the store of lowered numbers may have a new entry (`cells/leaf_data.py:305-307`). It is complete before the test at `cells/leaf_data.py:309` and is the same minimum that any other block of the cell would compute.

**Computes.** Nothing itself; see the page of `cells/leaf_data.py`.

**Why.** The four points above.

**Used by.** `CellLeaves.run` (:266).

**Open.** Nothing.

## `CellLeaves.run` (lines 256-442)

**Assumes.**
- *Blocks.* `blocks` are different numbers l ≥ 0, `maps` has an entry for each, and c is active in each. *Caller: `task` (:452) hands over the sorted keys of `maps`, which `task_list` fills only with active blocks (:510); at :460 it hands over a part of them.*
- *Extra degrees.* If 0 is in `blocks`, then `xi_volume` = 0. Block 0 ignores this number but shares the store of products, and the store does not record it (`cells/cell_form.py:1338`). *Caller: `task` passes 0 at :452 and leaves out l = 0 at :456.*
- *Form, coupled.* Let G(ω) be F at the frequencies ω, after the minimum over y and then the maximum over v; it is a form in (ξ, x, e). The callee gives a pair S and k = the number of the ξ, which come first, then the x for n = −J, …, J, then the columns. If all words of the lower triangle of S are finite, S lies below G(ω); otherwise nothing is claimed. That they are finite is not tested by the callee, but `eliminate_front` (:374) refuses the pair if one of them is not (`arith/front.py:386, 406`; its first conclusion). Between :363 and :374 only `column_weights` (:373) reads the numbers of S, for a scale. If it is asked for several ω, one call leaves nothing changed for the next. *Contracts of `cell_form` (`cells/cell_form.py:1523`), conclusion 1, and `FrequencyForm.block` (`cells/elimination.py:435`).*
- *Form, uncoupled.* Before the maximum over v, the form is at least a sum over n of member forms M_n, which have only e in common. For each n the callee gives a ball matrix whose lower triangle encloses that of a Hermitian matrix below M_n after the maximum over v and the minimum over ξ. *Contracts of `cell_form`, `FrequencyForm.__init__` (conclusion 4) and `FrequencyForm.blocks` (`cells/elimination.py:491`).*
- *One form for several blocks.* *Sections `class_key`, `merged`, `common_part`.*
- *Elimination of ξ.* If `eliminate_front` returns and raised no pivot, then the ξ-part of S is positive definite, and the lower triangle of the remaining pair stands for a matrix below the minimum over ξ. In this triangle all words are finite, the high words are below 10³⁰⁰, |l| ≤ 2u|h| in each part, and the diagonal is real. Above the diagonal the content has no meaning. *Contract of `eliminate_front` (`arith/front.py:258`), which concludes all of this, also for the low words. `congruence_pair` needs it. It needs 1 ≤ k and tests this itself. (By reading each own mode has at least one ξ: `cells/cell_geometry.py:324-333`, for example the place (0, 0) of the first list there.) "No pivot raised" is tested at :375.*
- *Maps.* x = T_n·x', where x' are unknowns of the whole block. T_n is real and depends on |n| only. It is given in balls with |l| ≤ 2u|h|, or it is a selection: each column has one 1 and else 0. Its rows stand in the order of the x of mode n. *Contract of `_cell_map` (`cells/skeleton_maps.py:95-164`), conclusions 2 to 5. "Selection" is tested at :424 and `cells/block_zero.py:213`; "not a number" fails both tests.*
- *Change of unknowns.* *Contracts of `congruence_pair` (`cells/block_zero.py:202`), `hermitian_ball` and `batch_from_ball` (`cells/elimination.py:302, 311`), `short_product_batch` (`arith/balls.py:1099`).*
- *Dropped hold columns.* In an uncoupled cell, for an n without hold data, the member form M_n does not depend on the hold columns. So the matrix below it stays below it if these columns are set to 0, that is left out. *Contracts of `_hold_columns` (`cells/cell_form.py:1037-1103`: terms only for modes with hold data) and of `FrequencyForm.blocks`, conclusion 3 (a column that is exactly 0 for a mode is exactly 0 in the result). That no two n are joined is tested at `cells/elimination.py:402-403`; the block (e, e) goes to one n with hold data, all others get exact zeros (:326, :332, `cells/elimination.py:415-419`).* The test at :419 looks only at the high words. It is an extra test and does not supply this. If the callee took its second way (`cells/elimination.py:528-544`), the diagonal there is not 0, the test fails and the unit stops; no wrong leaf results.
- *Frequencies.* `omega` is an exact fraction. *`cells/leaf_data.py:376-381`.*
- *Block 0.* *Contract of `RealBlockZero.cell` (`cells/block_zero.py:464`).*
- *Fault word.* No report is lost. *All arithmetic runs on the one current stream. The second stream (:277) only copies (`to_host`), and the threads that write files start no work on the card. The word is read on the computing stream after the work. Each worker is a process with its own word.*
- *Global values read:* the options `common_part`, `q`, `theta_B`, limits of memory, `HOLD_PARTS`. The memory limits decide only what is kept and whether it is kept on the card or on the host.

**Concludes.** All outputs:
1. the result table R and the table `out`, returned;
2. calls `emit(l, parts, events, buffers)`, if `emit` is given;
3. changed global values: the size of the store of geometries (J + 2), the store of field products (cut to two entries, more may be cleared), the fault words (set to 0 after a failure), the store of lowered numbers (see `CellLeaves.data`), the default random generator of the card (by `eliminate_front`), pinned host memory.

*Stores inside one call.* The stores of shared products (:278) and of closing matrices (:279) are new in each call. All forms of the call have the same cell, the same fields, the same q, Q and θ_B, and the same `xi_volume`: the given one, which is 0 if block 0 is among the blocks. *`memoized` on the page of `cells/cell_form.py` relies on this.*

For each l in `blocks` exactly one of two cases holds.

- **Failure:** R[l] = (nothing, reason). No matrix of l is in `out`, and none was emitted.
- **Success:** R[l] = (Q, tag, record), and the matrices of l are in `out[l]` or were emitted once, together with the events after which they are readable. With `emit`, this happens for the blocks l ≥ 1 of coupled cells; all others are in `out`. Then:
  - (a) Coupled, l ≥ 1: there is one part (H, L). If all words of its lower triangle are finite, then for all x', e: the form of H + L at (x', e) is at most min over ξ, y of max over v of F at x = T·x'.
  - (b) Uncoupled, l ≥ 1: there are 2J + 1 parts for n = −J, …, J, in this order. If all words of their lower triangles are finite, the sum of their forms is at most the same quantity.
  - *Finite* is not tested here for the last diagonal: the last subtraction in `congruence_pair` (with balls) or in `batch_from_ball` (`cells/elimination.py:311-327`) could overflow. Example for the second, order 1: h = 2¹⁰²¹ with radius 7·2¹⁰²⁰ gives a leaf that is "not a number", and the leaf is recorded as good. *Later test, in the stage of the trees: `elimination/kernels/factor.cu:358-360, 369`, for a packed leaf `elimination/kernels/factor.cu:130`; "not a number" and infinity fail both. Each leaf passes one of the two (`elimination/block.md`, `eliminate_block`).* So such a leaf stops the run later. The same holds for the high words of the leaves of block 0 in (c).
  - (c) Block 0: the real leaves of `RealBlockZero.cell`, in the order of its list. If the high words of their lower triangles are finite, the sum of their forms has the bound in conclusion 3 there.
  - (d) The y-part of F is positive definite (contract of the callee), and so is the ξ-part after y and v are removed (test :375 or `cells/elimination.py:528-540`). So a leaf hides no negative direction. `count/tree_stage.py:157` relies on this when it records 0 for this number.
  - (e) The order of the unknowns is: columns of T_n for n = −J, …, J; then the hold columns kappa, zeta (in an uncoupled cell only for an n with hold data); then the port columns. *This is the order of the lists that `assembly/index_checks.py:828-844` compares.*
  - (f) The diagonals of H and of L are real (`congruence_pair`, `batch_from_ball`). For l ≥ 1 both arrays are of complex type, for l = 0 of real type. *`block_call` (`count/tree_stage.md`) uses both. For a leaf that is packed first this is the only supplier of the real diagonal, since no line tests it there (`elimination/block.py:343`).*
  - (g) The record belongs to the matrix: see `CellLeaves.run.summary`.

Branches and options. Covered are: with and without `emit`; one block or several; with and without columns; with and without the common part; maps in balls or selections; `xi_volume` ≥ 0 for l ≥ 1. For J ≥ 20 or 22 only unused memory is given back. An empty list `blocks` gives two empty tables.

**What is used after a failure.** Failed tests and arithmetic faults are caught only at :249, :304, :339, :378, :394.
- :249: see `CellLeaves.data`.
- :304 (block 0): all stores are cleared, whatever the reason.
- :339 (form of a class) and :394 (uncoupled class): all blocks of the class fail. What stays in the stores is described at `CellLeaves.run.reset_after_fault`.
- :378 (one block of a coupled class): this block fails. If a fault was reported, the remaining blocks of the class fail too and the common form is dropped. If not, the next block uses the same form, which the failed call has not changed. Blocks finished earlier stay: their word was read as 0 at :377.
- Failures at :164, :176, :240, :270, :419, :424, :435 and inside the calls at :426-432 are not caught. They end the whole unit. The same holds everywhere for errors of other kinds, for example a division by the exact number 0 or an error of the library.

**Computes.** Exact object, for l ≥ 1: the matrix of the form (x', e) ↦ min over ξ of max over v of min over y of F(T·x', e, ξ, y, v), or a smaller one. Steps:
- Sort the blocks into classes by `class_key`; make one form for each class from `merged`, with frequencies 0 for a class that is treated by the frequency form.
- *Coupled:* S from the callee at the frequencies of l. Then S' ≤ S_zz − S_zξ·S_ξξ⁻¹·S_ξz for z = (x, e), by `eliminate_front`. Then H + L ≤ R\*·S'·R with R = diag(T_{−J}, …, T_J, 1), by `congruence_pair`, if the diagonal of H + L is finite.
- *Order of the classes:* those with columns first, then the plain ones (:320).
- *Uncoupled:* for each n a ball matrix X. Blocks whose X lie in the same batch and whose maps are the same object are treated together, with the maps of the first of them (:402-408). The same object T_n comes with the same balls, since both are made together for one numbering (`cells/skeleton_maps.py:240-245`). Drop the hold columns if n has no hold data. With R = diag(T_n, 1): for a selection pick rows and columns, without error; else X becomes the ball product R\*·(X·R). Then `batch_from_ball` takes the centre and lowers the diagonal by at least the row sums of the radii.
- Read the fault word, then hand out the matrices.

All rounding errors are paid by lowering diagonals inside the callees. `run` itself adds no allowance.

**Why.** Notation: 𝓔(y, ξ, x, e, v) is the amount F of block l; "inf" and "sup" stand for min and max, and sup may be +∞. 𝓔^d is the amount formed from the description `d` of the class with the true frequencies of l.

*Step 0, exactly one case.* A block l ≥ 1 with a failed description gets a failure at :268 and enters no class. Each other block l ≥ 1 is in exactly one class (:270). Each class is treated once, and at its end each member has a result: after a failure of the form or of `blocks`, `fail` fills in all members (:340, :395); in the loop :358-390 a member gets a failure (:379) or a success (:390), and if the loop is left early (:382), `fail` has filled in the rest (:381). `fail` changes no result that is there. In the loop the matrix is handed out (:384-389) only after the last caught test, so a failed block has no matrix, and a success is never turned into a failure. The blocks are different, so nothing is emitted twice. Block 0 has its own branch :299-306, and there both assignments come after the call that can fail.

*Step 1, the description.* 𝓔^d ≤ 𝓔 for all arguments. For a class with one block `d` is the description itself. For several blocks this is `merged`. With a common part A the numbers of the sources are smaller once more, or a term ≤ 0 is added (`common_part`). That the form of the first block L0 with the frequencies of l is the form of l is `class_key`: the form reads l only through the numbers of the key and the frequency. The frequencies come in the right order, since the own modes stand first, for n = −J, …, J, in every description (:245, :317-318).

*Step 2, coupled cells.* Put z = (ξ, x, e).
- The pair S of order n_x satisfies z\*Sz ≤ sup_v inf_y 𝓔^d. For a class with several blocks, or without columns, this is `FrequencyForm.block` applied to the matrix M(ω) of `cell_form`, conclusion 2. For one block with columns (`single`) it is `cell_form`, conclusion 1, and the true frequencies stand in the modes already (:334). Both contracts say it only if the words of the lower triangle are finite. If `eliminate_front` returns with no raised pivot, they were finite (its first conclusion).
- At :374 the first k unknowns are all ξ: k is `n_xi` in both cases. By `eliminate_front` and the test :375, S is positive definite on the ξ, and the rest S′ satisfies (x,e)\*S′(x,e) ≤ min_ξ z\*Sz. `weights2` (:373) is only a scale; nothing is assumed of it.
- The last nc columns are the columns e: nc is `n_x` minus the end of the x, or `n_cols`. So the maps in the list, T_{−J}, …, T_J and the identity of order nc (:368-371), have as many rows as S′; `congruence_pair` tests it. S′ has the properties that `congruence_pair` needs, by `eliminate_front`. If the diagonal words of its result H + L are finite, then form(H+L; x′, e) ≤ form(S′; T·x′, e), with the exact maps T_n (its conclusion 1). This is the condition in (a); the item *Finite* there names the later test.
- The fault word is read at :377, after all this work on the same stream. A report of the form itself (:334) is also found here, for the first member at the latest.

Together, with x = T·x′:
form(H+L; x′, e) ≤ inf_ξ sup_v inf_y 𝓔^d ≤ inf_ξ sup_v inf_y 𝓔 ≤ inf_{ξ,y} sup_v 𝓔.
The last step is sup_v inf_y ≤ inf_y sup_v, true for every function. This is (a).

*Step 3, uncoupled cells.* Let M(ω) be the matrix of `cell_form`, conclusion 2, at the true frequencies of l. For w = (ξ, x, e, v) it satisfies w\*M(ω)w ≤ inf_y 𝓔^d. By `FrequencyForm.__init__`, conclusion 4, w\*M(ω)w is the sum over n of the member forms M_n(ξ_n, x_n, e, v_n), which have only e in common. The block (e, e) stands in one member, `hold_owner`, and is exactly 0 in the others. So a single M_n need not lie below the part of 𝓔^d with this n; only the sum is compared with 𝓔^d. Put g_n(x_n, e) = inf_{ξ_n} sup_{v_n} M_n. For fixed x and e the unknowns ξ_n, v_n of different n are independent, and no g_n is −∞, by the next item. Hence Σ_n g_n(x_n, e) = inf_ξ sup_v w\*M(ω)w ≤ inf_ξ sup_v inf_y 𝓔^d.
- `blocks` gives for each n and each member a ball matrix whose lower triangle encloses that of a Hermitian matrix Y with form(Y; x_n, e) ≤ g_n(x_n, e). `hermitian_ball` makes it valid in all entries.
- *Columns.* Let kh be the number of hold columns; they stand before the port columns. If n has hold data, or if there are none in the cell, all columns are kept. Otherwise M_n does not depend on the hold columns: its entries there are exactly 0 (assumption "Dropped hold columns"; n is not `hold_owner`, because that one has hold data, :326, :332). So g_n(x_n, e) = g_n(x_n, e⁰), where e⁰ is e with zeros in the hold columns, and this is ≥ form(Y; x_n, e⁰), the form of Y without these rows and columns. The enlarged map R (:411-416) does exactly this: it has T_n in the first rows and one 1 for each kept column. Its copy in balls has radius 0 and low word 0 in the new places.
- *Selection.* The test :424 says that all entries of R are 0 or 1 and that the sum of each column is 1. Such sums are exact, so each column has one 1, at the place p that `argmax` finds. Then (R\*YR)_{ab} = Y_{p_a p_b}: line 426 picks entries and rounds nothing.
- *Balls.* `short_product_batch` gives an enclosure of Y·R and then of R\*·(Y·R), with the exact real R. It wants |l| ≤ 2u|h|; it tests this itself, and a violation is a report in the fault word.
- *One batch for several blocks.* The blocks of a batch share the array X and the list object of the maps, so they have the same maps. `rows` picks for each its own matrix. While `O` and `maps` exist no other object can get the same identity.
- `batch_from_ball`: if the lower triangle of the pair (h, lo) is finite, its form is ≤ that of R\*YR. So the part for n is at most g_n at x_n = T_n·x′_n.

The sum over n of the parts is ≤ Σ g_n ≤ inf_ξ sup_v inf_y 𝓔^d ≤ inf_{ξ,y} sup_v 𝓔 as in step 2. The word is read at :435, after all batches of the class and before any result is recorded. This is (b).

*The compositions, conclusion against hypothesis.* What each step gives, set beside what the next theorem or page asks. "Lean" names a theorem with whose statement the comparison was made; "page" a page section with which it was made (some of these sections have theorems in Lean, which were not compared here).

| step: what it gives | next: what it asks | result |
|---|---|---|
| `assemble`, conclusions 1, 2 (page): F°, H_j° Hermitian; the lower triangles of F, H_j enclose; F_j encloses; no term between y_j and y_k; F_j° exactly 0 outside the touched groups and the added columns | `eliminate_y.contract` (Lean): `F0_hermitian`, `F_encloses` (j ≤ i), `H_hermitian`, `Hyy_encloses` (b ≤ a), `Fy_encloses`, `G_zero` | the same statements; the sizes asked there are on the page `cells/elimination.md` |
| the same, and conclusion 5 (no entry between two own modes, uncoupled) | `FrequencyForm.__init__` (page) | the same |
| `cell_form`, conclusion 2 and its Why (page): w\*M(ω)w ≤ inf_y 𝓔^ω, through q_ω ≤ 𝓔^ω; V_i is `own_row_freq[i]` | `FrequencyForm.__init__`: "V_i encloses the factor of ω_i" | the same; ω of a mode enters the rows at `cells/cell_form.py:447` and `:450` only |
| `eliminate_y.contract` (Lean): if the diagonal of the pair is finite, its lower triangle is finite and the bound holds; then `eliminate_front.contract` (Lean): the lower triangle of its input is finite | the bound for the pair | the step after supplies the "finite": it gives a finite lower triangle of its input |
| `eliminate_front.contract` (Lean), on the remaining indices: finite, \|l\| ≤ 2u\|h\|, \|h\| < 10³⁰⁰, \|l\| ≤ u\|h\| where \|h\| ≥ 2⁻⁹⁶⁹, real diagonal, form below that of the input | `congruence_pair.contract` (Lean): lower triangle finite, low words 2u, big entries small, below 10³⁰⁰ | the same |
| `congruence_pair.contract` (Lean): if all diagonals are finite, the form is below; real diagonal; low words 2u; off the diagonal finite | `RealBlockZero.real_leaf.contract` (Lean): `Piece.Ok` | `low` is met. `herm` is not given by `congruence_pair`: it is the Hermitian copy of `cells/block_zero.py:453`, which keeps sizes and finiteness. `sign`, `distinct`, `one_part`, `weight`, `large` come from other sections. "Diagonal finite" is concluded there (`AllFin`) |
| `elimination.hermLower_low` (Lean): keeps the weak sense in all entries | `CellLeaves.run.contract` (Lean): `hermitian_ball_encloses` | the same (`contract_calls`) |
| `batch_plain.contract`, `batch_adj.contract` (Lean) | `CellLeaves.run.contract`: `PlainProduct`, `AdjointProduct` | the same (`contract_calls`) |
| `batch_from_ball.contract` (Lean) | `CellLeaves.run.contract`: `from_ball` | the same statement; `batch_from_ball.contract` has in addition n < 2²² and the facts on `clamp` and `frexp` (`contract_calls`) |
| `blocks`, conclusion 2 (page), **second way**: the lower triangle has only \|l\| ≤ 2u\|h\| | `X_below`, `X_diag` of `batch_from_ball.contract` and of `CellLeaves.run.contract`: the weak sense | the same (`blocks.Claim`) |

*The second way.* There T is the stored pair itself, with radius 0, and the low words need not be small in the full sense (`Audit/Common/Words.md`, section 2). The theorems ask only the weak sense: below the diagonal of X as stored, and on the diagonal with the imaginary words set to 0. `FrequencyForm.blocks.Claim` gives both. `hermitian_ball` (`elimination.hermLower`) and `batch_from_ball` keep or need only this, and the batched product asks only this of its factors and returns the full sense. So one theorem covers both ways and both kinds of map.

*Step 4, the other claims.* (c) is `RealBlockZero.cell`, conclusions 1 and 3. (d): the y-part is `cell_form`, conclusions 1 and 2. For the ξ: in a coupled cell sup_v inf_y 𝓔 at x = 0, e = 0 is ≥ ξ\*S_ξξ ξ, and S_ξξ > 0; in an uncoupled cell it is conclusion 1 of `blocks`. (e): the columns of diag(T_{−J}, …, T_J, 1) in this order; the hold columns come before the port columns in the form (places n_x − n_cols onwards, `cells/cell_form.py:1059`, and the last places, `cells/cell_form.py:1380`). (f) is conclusion 2 of `congruence_pair`; `batch_from_ball` writes real numbers into the diagonals. (g) is the section on `summary`.
The changed global values are read off: :272-275, :284-291, and the contracts of the called functions. ∎

*From F to the exact form of the cell.* The sum of all leaves is used later as a lower bound of the exact form, so every leaf rests on this step. The step from F to that form is the theorem of `Audit/Common/CellForm.md` (section 5; for uncoupled cells and for the blocks −l see section 8, items 3 and 4, which are by hand only). The theorem is proved by hand and in Lean (`Common.CellForm.leaves_below_form`). It is relative to hypotheses. Not proved there are H11 (one set of numbers in the whole cell), which stands only through the bits of the C library (`Audit/Common/Assumptions.md`, section 8, L10), and H12 (the same matrices in all blocks), which is taken for granted through the 64-bit keys ([glue]: `Audit/Common/Assumptions.md`, section 8, N27). H1 (the exact matrices of the geometry) has proofs by hand on the page `cells/cell_geometry.md`; in Lean only parts of them have theorems. H5 (the errors of the holds) can fail for a cell at the edge of the support (`LIMITS.md`, row 3); this does not occur on this data.

This function stands on `class_key` and on contracts of other pages that are named above. That the same closing matrix is used in the leaves of two blocks is not a conclusion here. The record gives 16 hexadecimal digits for each such matrix; see the page of `cells/band_closing.py`.

**Used by.** `task` (:452, :460); in a self test `checks/selftest_stage.py:1032`. The results go on through `_run_cells` and `leaves_of_blocks` to `count/tree_stage.py:150-158` (matrices) and `assembly/index_checks.py` (records).

**Lean.** `cells.block_leaves.CellLeaves.run.contract_calls` (`Audit/cells/block_leavesCalls.lean`): only lines 422-432, the step for one batch of an uncoupled cell, from X and the map R of line 416 to the pairs, with `hermitian_ball`, both products and `batch_from_ball` the functions of the Lean files. If no product reports and the lower triangle of a pair is finite, its form at v is at most the form of Y at Rv. Assumed: at most 2²² columns, the facts on `clamp` and `frexp` (L6, L11), and that the ball map encloses R (`GaugedNumbering._cell_map`, conclusion 5, `cells/skeleton_maps.py:95-164`; the columns are added at `cells/block_leaves.py:410-416`). All other parts of this section, also the dropped hold columns and the sum over n, are proved by hand only.

**Open.** Nothing of its own. Handed on: the **[warning]** under `_stack` (page `holds/merge.md`): H5, the errors of the holds, can fail for a cell at the edge of the support (`LIMITS.md`, row 3). This does not occur on this data. The theorem of `Audit/Common/CellForm.md`, which leads from F to the exact form, is proved by hand and in Lean (`Common.CellForm.leaves_below_form`), relative to its hypotheses (`LIMITS.md`, section 5).

## `CellLeaves.run.reset_after_fault` (lines 282-292)

**Assumes.**
- All kernels that write the fault words ran on the current stream. *See "Fault word" in `CellLeaves.run`.*
- An entry is put into a store only when it is complete. *`cells/cell_form.py:1422-1428`, `cells/band_closing.py:340-341`, `cells/cell_geometry.py:206-207`.*

**Concludes.** Output: true if the exception is an arithmetic fault or if some fault word was not 0. Changed: all fault words are 0. If the result is true, the stores of closing matrices, geometries, field products and shared products are empty. If it is false, every entry that stays was computed without a reported fault.

**Computes.** No arithmetic.

**Why.** Reading the word waits for all work on the stream. A kernel that finds a fault sets a bit, and only a reading that raises or clears sets it back. A reading that raises sets only the first word that is not 0 back (`arith/residue_product.py:252-259`), but then the exception is an arithmetic fault, and `clear_faults` sets all words to 0. So a word 0 at this point, with no fault raised, means that no fault has been reported since the last reading. If a fault was reported, everything that may depend on it is dropped. The store of lowered numbers is not cleared; it is made on the host.

The store of index lists of `arith/backends.py:25` is not cleared either. Its entries are copies of lists made on the host, and no kernel writes into them (`arith/backends.md`, `index_tensor`). So a reported fault does not make them wrong. The one exception would be a kernel that writes outside of its own array after a wrong list of places. By reading no call hands over such a list (`arith/backends.md`, `BallBackend.accumulate` and `BallBackend.add_into`). `cells/block_leaves.py` itself makes no call of `accumulate` or `add_into`.

**Used by.** `CellLeaves.run` (:306, :341, :380, :396).

**Open.** Nothing.

## `CellLeaves.run.summary` (lines 345-355)

**Assumes.** The blocks of a class with several members satisfy L0 + d ≥ 0 for its first block L0 and all shifts d of the field. *Test and construction:*
- *Each closing key contains the reference frequency of its row, because its factors are > 0 (`cells/band_closing.py:27`, `cells/closing.py:51`).*
- *Let t be the option `closing_base_from`. For l < t the reference frequency is a(2l − n), for l ≥ t it is a(2t − n) (`cells/leaf_data.py:370-381`). For a ≠ 0 blocks below t are therefore alone in their class. For a = 0 the labels could be wrong, and then the run stops as in the example below.*
- *If a block has no neighbour block, its record has only labels (n, l), and moving them is right.*
- *`checks/mode_rule.py:63` demands that all shifts are below t, and `count/count.py:108` that all runs of blocks have the same t.*

**Concludes.** Output: (Q, tag, record). The record has the digits of the closing matrices M and of the matrices K₀ that were used for block l, under the labels of block l, and the *book*, the list of free numbers. This is the statement (B) of `check_summaries_complete` (`assembly/index_checks.md`) for the blocks l ≥ 1.

*The book and the matrix* (needed by `assembly/index_checks.py:905-1244`). The book is the one that `data` made for block l itself, with the weights w_α, the port coefficients of the band, the sources with columns and the number of extra degrees of the matrix put in (:350-351). The matrix was formed with exactly the numbers that the book describes, by `class_key`, points 1 to 5 (so also e, e_ω, a, A, x, y, υ, τ of the own modes). The lengths of block l enter the matrix only through y (`cells/leaf_data.py:137-156`), which is in the key. Exceptions:
- the six numbers and the shares of the sources are the minima of the class (`merged`), so at most those of the book;
- with a common part A, the numbers λ_s, λ_v, β_s, β_v that part A reads are minima over all plain blocks, also for the own modes. The share used is at most the one in the book where that is positive; where it is 0 the matrix has at most an extra term ≤ 0.

So a matrix that serves several blocks lies below the one that the book describes. The minima stand only in `used`. The entries `common`, `used`, `cls` and `base` are only information: no line of the program reads them (`assembly/index_layout.py:41-77, 101-105, 151-160` passes on only the entries that it names).

**Computes.** The labels of the form of L0 are moved by l − L0. No rounding.

**Why.** A label with a negative second block is stored with all three signs reversed (`cells/band_closing.py:312-329`). Such a label would have to be moved by −(l − L0). Under the assumption it does not occur in a class with several members.

*Example outside the assumption:* L0 = 1, l = 2, distance 3. The pair (n, 1, −2) is stored as (−n, −1, 2) and moved to (−n, 0, 3); right would be (−n, −2, 1). Then `assembly/index_checks.py:1140` misses a label and the run stops.

**Used by.** `CellLeaves.run` (:390, :439). The record is compared in `assembly/index_checks.py:1086-1148`.

**Open.** Nothing.

## `task` (lines 445-462)

**Assumes.** `maps` is the dictionary of the blocks of one cell. *Caller: `_booked_cell` (:835), from `task_list` through `_run_cells`.*

**Concludes.** Output: tables R and `out` as for `CellLeaves.run`. Each block has one result. A block l ≥ 1 whose reason of failure contains the words "positive definite" is tried again with 1, 2, … more inner degrees, at most `volume_retries` times and at most Q − q − 2 times. A new result replaces the old one; since only failed blocks are tried again, no success is lost. The number of extra degrees is in the record. `assembly/index_checks.py:1092` admits it only for l ≥ 1 and without ports. Block 0 is never tried again: it occurs only in the first call of `run`, and there `xi_volume` is 0 (:452, :456, :460). *`_prepare_modes` and `memoized` in `cells/cell_form.py` rely on this.* A block that succeeded is not computed again, so each leaf is emitted at most once.

**Computes.** No arithmetic on the matrices.

**Why.** Only blocks with a failure text go into the second call (:456), and a failed call has emitted nothing.

**Used by.** `_booked_cell` (:835); in self tests `checks/selftest_stage.py:1027, 1387, 1398`.

**Open.** Nothing.

## `task_list` (lines 492-532)

**Assumes.**
- `cells` names no cell twice. *Taken for granted ([glue]: `Audit/Common/Assumptions.md`, section 8, N27). For a list from the data no line tests it. It is true for this data.* *If the data give no list, the cells are the keys of a dictionary (:894).*
- If the option `split_large` is given, its cuts do not decrease. *Taken for granted ([glue]: the same entry). No line tests it. It is true for this data.*
- All blocks are below 10⁶. *Test afterwards: a block above this limit of a cell that is split would lie in no task, and `assembly/index_checks.py:892-903` demands a record for each active pair (l, c).*

**Concludes.** Output: a list of tasks, each a list of (cell, table of maps by block).
- With or without the first two assumptions, each active pair (l, c) lies in at least one task, with the maps of block l.
- Under these two assumptions it lies in exactly one.

**Computes.** Whole numbers. The estimated seconds decide only the order and the grouping.

**Why.** Each cell goes into one group, with all its active blocks (:510). A large cell is taken out of the groups and split by the intervals [−1, c₁), [c₁, c₂), …, [c_m, 10⁶). A chain of intervals from −1 to 10⁶ meets each l at least once, and exactly once if the cuts do not decrease.

*The first two assumptions, taken for granted.* Nobody tests the first two assumptions. `cells/leaf_setup.py:122-124` reads the cuts without a test, and `count/leaf_stage.py:107-109` turns the list of cells into a set before it counts. Example: cuts (10, 5) give [−1, 10), [10, 5), [5, 10⁶), so blocks 5 to 9 of a large cell are computed twice, perhaps by two processes that write the same file. The matrix can then come from one computation and the digits in the record from the other. This matters only if the two computations differ in some bit. *Overlapping writes stop the run:* all renamings of a task come after its last write (:874-880). If the second computation opens the file before the first has renamed it, one renaming finds no file, and the error ends the unit. The same holds if both lie in one task. So a wrong pair of matrix and record needs a second write that begins after the first renaming, and records that arrive in the other order (:926-927). *On this data it does not occur:* no list names a cell twice, and the cuts are 3, 9, 18 (`Audit/Common/Assumptions.md`, section 8, N27).

**Used by.** `leaves_of_blocks` (:898).

**Open.** Nothing.

## `BlockRange.__init__` (lines 538-555)

Exact. It has a section because `CellLeaves.run`, `task_list` and `BlockRange.index` use its tables. **Assumes.** `blocks` is a list of block numbers. *Test :540: not empty, consecutive, ≥ 0.* `block_numbering` depends on l only through the set of active cells, apart from names that :598 replaces. *Its contract, conclusion 2 (`cells/skeleton.md`).* **Concludes.** Outputs: the fields `blocks`, `active`, `numbering`, `zero`, and the store of column names of the setup (:550).
1. `active[l]` is the set of the cells whose last block is ≥ l. So these sets do not grow with l.
2. `of(l)` is the output of `block_numbering` for block l. `maps(l)` gives for a cell the pair (list of T_n, list of ball maps or nothing) for n = 0, …, J.
3. If 0 is in the range, `zero` is the object for block 0, and its maps T equal those of the range as doubles. *Test :553-555.* The test does not compare the balls; both come from the same function `block_numbering`, and block 0 uses its own.

**Used by.** `leaves_of_blocks` (:893); in a self test `checks/selftest_stage.py:1743`. **Open.** Nothing.

## `BlockRange.index` (lines 565-601)

Exact. It says which unknown each row of a leaf matrix is. **Assumes.** `entries` has a successful result for each cell in it. *Caller: `leaves_of_blocks` (:932-934).* The setup of this process and that of the workers are equal. *Both come from `leaf_setup_of` with the same first block and the same folders (`count/leaf_stage.py:37-44, 79-82`).* Contracts of `block_numbering` (`cells/skeleton.md`), `add_columns` (`cells/columns.md`) and `RealBlockZero.build` (`cells/block_zero.md`).

**Concludes.** One output, a table; nothing is changed.
1. *Leaves.* It lists **all** leaves of the block, also of cells that this unit did not compute. For l ≥ 1 a coupled cell has one leaf "C", an uncoupled one the leaves n = −J, …, J in this order; the unknowns are those of `block_numbering`, then the numbers of the columns from `add_columns`. For l = 0 the list is that of `RealBlockZero` in its order. So the k-th leaf of a cell belongs to part k of its file.
2. *Kept unknowns.* For l ≥ 1: the unknowns on the plane z = 0, then all columns. For l = 0: as `RealBlockZero.build` says.
3. *Records.* The index bears the number l, and Q, tag and record of each cell c in `entries` stand under c, unchanged and complete, with the whole book; the options and boxes of the setup with which the leaves were formed; and `shared`, a key of 64 bits made from the options in `FORM_KEYS` (:467-469), all boxes and all numbers Q_K. The key is compared for all blocks at `count/assembly.py:145-147`. Equal keys do not strictly imply equal data. *Not in the key:* the raise, the row weights, the port rules, the cap of the lengths and the rule for far closings.

**Computes.** Lists of whole numbers. The columns are grouped by kind (:592-595); a complex column with sign −1 gets the name of its mirror image, by `mirror`.

**Used by.** `leaves_of_blocks` (:934). *Tested later against a new computation from the same functions:* `assembly/index_checks.py:383-461` for block 0, `:783-860` for the others.

**Open.** Nothing.

## `merge_indexes` (lines 604-614)

**Assumes.**
- The indexes belong to one block, with the same number of unknowns and the same kept unknowns; no later one has a cell in common with the first. *Tests :608-610.*
- Each lists all leaves of the block, not only those of its unit. *Section `BlockRange.index`.*
- The lists of leaves, with the numbers of their unknowns, are the same in all indexes. *Contract of the only caller, `index_of_block` (`count/tree_stage.md`), conclusion 4, for an accepted run. No line compares the lists.*

**Concludes.** Output: one index; the given ones are not changed. The tables Q, tag and record are the unions over the units. Everything else, also the list of leaves and the options, comes from the first index. `assembly/index_checks.py:828-844` compares the list of the first index with a new computation. The lists of the other units, with which their matrices were made, are compared with nothing; so the assumption is needed. The options and the key `shared` of the other units are dropped, and `count/assembly.py:145-147` does not see them. *Instead:* `count/count.py:98-109` compares the options of all runs of blocks in the data, except nine names; `assembly/index_checks.py:992-995, 1074-1078` tests the port rules (for blocks with ports), the raise, the row weights and τ in the records of the single cells; `assembly/index_checks.py:1044-1053` compares the lengths and the closing numbers of two blocks that see each other; boxes and Q come from the same data file.

**Computes.** Unions of tables.

**Why.** The test at :610 makes each table entry unique. It compares each index only with the first. Two later indexes with a common cell are found by `count/leaf_stage.py:109`.

*Why the assumption is needed.* Example: a leaf of the second unit has the unknowns (1, 2, 3) in the list of that unit and (2, 1, 3) in the list of the first. Block, number of unknowns and kept list agree, so the tests pass, and the matrix would be added at wrong places. The argument at `index_of_block` excludes this. The lists depend on the data, on l and, through `add_columns`, on the options of the first block of the unit. Two units with different options cannot both have port columns, and equal kept lists then force the same columns.

**Used by.** `count/tree_stage.py:82`.

**Open.** Nothing.

## `_start_worker` (lines 709-737)

It sets up a worker process. It has a section because other pages use its tests.

**Assumes.** The arguments are those of `leaves_of_blocks` (*:908-909, the only call*).

**Concludes.** Outputs: the table `_worker` of the process; its card, processors and switches of PyTorch. If it returns:
1. In this process the arithmetic of the host passed the tests of `host` in `arith/float_checks.py` (*:726; what a pass says, and what not: `Audit/arith/float_checks.md`, `host`*). The card is not tested here but by the parent (`driver/worker.py:257-260`).
2. Each result of an earlier stage that was read to make the setup is in the list of the parent, with the same stage, unit and digest. *Test :728-730.* It compares in one direction only, which is enough. Files of the input data are not in this list; see `leaves_of_blocks`, Why.
3. The object for block 0 has the layout, leaves, maps and record of the parent, and the setup of the worker.
4. Products of 32-bit matrices are not shortened (*:720-725*). A text search found no such product in `cells/` or `arith/`, so nobody here relies on this.

**Computes.** Nothing.

**Why.** Reading of the lines. If a test fails, the process ends and gets no task; see `leaves_of_blocks`.

**Used by.** `leaves_of_blocks` (:908). Conclusion 1 is used on the page of `checks/underflow.py`.

**Open.** Nothing.

## `_write_leaf` (lines 801-827)

**Assumes.** The parts are square pairs whose copies are complete after the events. *`to_host`; the function waits at :806-807.* The parts have the order of the index. *`CellLeaves.run`, conclusions (b), (c), and `BlockRange.index`, conclusion 1.*

**Concludes.** Outputs: one file with the ending `.part`; the number of parts that are not square (0 here); the buffers go back to the pool, also after an error in copying or writing. For part k the file has the lower triangles of H and of L, row by row, bit for bit. *Specification: NumPy `savez` and `load` keep the bits.* The upper triangles are not stored. This loses nothing, since a leaf is read as the Hermitian matrix of its lower triangle: `count/tree_stage.py:150-158` and `elimination/block.py:42-73`. The reader gives leaf i of the index the part whose number is the place of i among the leaves of its cell (`count/tree_stage.py:125-130`).

**Computes.** Copies only.

**Why.** The wait at :806-807 comes before the first reading. A slice of a batch is copied before its triangle is taken.

**Used by.** `_run_cells` (:864, :870), in threads that start no work on the card.

**Open.** Nothing.

## `_run_cells` (lines 855-881)

**Assumes.**
- No two tasks write the same file. *`task_list`. It does not conclude this for two kinds of data, which do not occur here.*
- `result` raises the error of a writer again, and `os.replace` puts the whole file in place or raises an error. *Specification: `Assumptions.md`, section 8, N18, by documents, also for a missing source. The missing source matters only for the two kinds of data named above.*

**Concludes.** Outputs: for each cell its table R, and a count of non-square parts for each block. Changed: files. If the function returns, then for each success in R the file `<l>/<cell>.npz` is complete: all writers have ended, an error in a writer is raised again (:878), and only then the files get their final names (:880). For a failed block no file is written. If the function raises, the unit fails.

**Computes.** Nothing.

**Why.** The order of the lines: wait for all writers, ask each for its error, then rename.

**Used by.** The worker processes started by `leaves_of_blocks` (:912).

**Open.** Nothing.

## `leaves_of_blocks` (lines 884-935)

**Assumes.** `blocks` are consecutive numbers ≥ 0. *Test :540.* An exception inside `_run_cells` reaches the parent through `imap_unordered`. *Specification: `Assumptions.md`, section 8, N18 (source of Python 3.13.5).* If it did not, the parent would still need one result for each task (:913-917) and could not return. An exception in `_start_worker` does not: that process ends, and :919-923 notices it. Results of earlier stages that a worker reads are the same as those of the parent. *`_start_worker`, conclusion 2.* The model files are not changed during the run; the list of files that the unit read does not contain them (see Why). *Taken for granted ([glue]: `Audit/Common/Assumptions.md`, section 8, N27).*

**Concludes.** Output: for each block an index with the records of all cells that succeeded, the list of cells that failed with the reasons, the number of parts that are not square, and the list of earlier results that were read. The record that a task returned for cell c and block l stands under this c and this l (:924-927, :932-934). If a pair (l, c) lies in two tasks, the record that arrives last stays; see `task_list`. Changed: the leaf files. If the function returns, every task was run to its end. A worker that dies is noticed at :919-923 and stops the unit. The function returns also if cells failed; its caller demands that none did (`count/leaf_stage.py:87`). A cell that the data forgot is found by `count/leaf_stage.py:109` and `assembly/index_checks.py:892-903`.

**Computes.** Nothing.

**Why.** The loop at :913 takes one result for each task, and an exception of a task is raised there again.

*The model files are missing in the list of files that the unit read.* The workers open them (:835, `cells/leaf_setup.py:410`), and nobody hands the names back. The hold files and port files are opened by the parent too (:550), so they are in the list. The test "no data file was read with two contents" (`final.py:322-323`) therefore does not see the models that the leaves used. It does harm only if a model file is changed during the run. That a file is changed and changed back is excluded by a standing assumption (`Assumptions.md`, section 8, N9). But a change that stays can escape too, if it comes after the stage `cell_models`, the last one before the leaves that lists the model files: of the later stages, `assembly` reads them in child processes in the usual case (`assembly/skeleton_data.py:330, 366`), `selftest` lists only the few that its units open themselves (for its tests of the index it too reads all of them in child processes, `checks/selftest_stage.py:1952, 3176`), and what `side_conditions` reads is compared with nothing (`Audit/Common/Assumptions.md`, section 8, N27). *What settles it:* the checksums of all data files after the run. See also `_opened` on the page `data/read.md`.

**Used by.** `count/leaf_stage.py:80`.

**Open.** Nothing.

## Other functions

| lines | function | kind | what it does |
|---|---|---|---|
| 44-48 | `mirror` | glue | changes the sign of the first number of a port name; used only for names in the index (:592) |
| 51-52 | `on_card` | glue | copies an array to the card as doubles |
| 59-62 | `PinnedPool.__init__` | glue | empty pool of host buffers |
| 64-72 | `PinnedPool.take` | glue | gives a free buffer, makes one, or gives none if three exist |
| 74-76 | `PinnedPool.give_back` | glue | returns buffers after the file is written |
| 147-148 | `merged.share` | part of `merged` | minimum of the shares over a class |
| 187-194 | `memory_need` | glue | estimated gigabytes of a cell; decides only the booking of the card |
| 197-199 | `whole_card` | glue | whether a cell gets a card alone |
| 202-205 | `card_booking` | glue | gigabytes to book |
| 208-224 | `memo_budget` | glue | gigabytes for stored products; decides what is kept, not what is computed |
| 230-235 | `CellLeaves.__init__` | glue | keeps the data of the cell |
| 252-254 | `CellLeaves._maps_on` | glue | part of `CellLeaves.run`: lists the maps T_n for n = −J, …, J, using the map of \|n\| |
| 294-297 | `CellLeaves.run.fail` | glue | writes the reason for all blocks of a class that have no result yet |
| 317-318 | `CellLeaves.run.omegas` | part of `CellLeaves.run` | exact frequencies of the own modes of block l |
| 473-475 | `_leaf_file` | glue | file name of a cell; also used at `count/tree_stage.py:144` |
| 478-479 | `_leaf_name` | glue | name of a leaf in the index |
| 482-489 | `_cost` | glue | estimated seconds; only the order of the work |
| 516-518 | `task_list.large` | glue | whether a cell is split |
| 557-558 | `BlockRange.of` | glue | numbering of block l |
| 560-563 | `BlockRange.maps` | glue | the maps of a cell in block l |
| 617-629 | `rebuild_lower` | never called | only used by `leaf_reader` |
| 632-635 | `_same_bytes` | never called | |
| 638-671 | `leaf_reader` | never called | `count/tree_stage.py:115` has its own reader |
| 649-652 | `leaf_reader.path` | never called | |
| 654-662 | `leaf_reader.read_leaf` | never called | |
| 664-667 | `leaf_reader.as_form` | never called | |
| 680-687 | `_cores` | glue | reads a list of processor numbers |
| 690-706 | `_place_near` | glue | places the process near its card |
| 740-745 | `_free_caches` | glue | empties two stores |
| 748-753 | `_resident` | glue | gigabytes in use |
| 756-785 | `_book` | glue | waits until the card has room |
| 788-791 | `_release` | glue | gives the room back |
| 794-798 | `_leaf_path` | glue | path of a leaf file inside the output folder |
| 830-840 | `_booked_cell` | glue | runs `task` for one cell between booking and release; opens the model file of the cell (:835) |
| 843-852 | `_unpin` | glue | frees pinned host memory after all writers have ended |
| 862-864 | `_run_cells.emit` | glue | hands a finished leaf to a writer thread; it is called only while its own cell is computed |
