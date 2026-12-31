# assembly/skeleton_data.py

The matrices of the blocks use numbered unknowns on the sides and corners of the mesh. The numbering comes from `cells/skeleton.py`. This file turns it into plain tables: the place, mode, slot and kind of each unknown, the unknowns of each cell and mode, the unknowns that were deleted, and the list of unknowns with n ≠ 0 on the plane z = 0.
It also collects, for each cell, which harmonics its model has, which modes its cell columns (*holds*) have, and which *ports* (extra functions that several cells share) act on it in which mode.
Nothing is rounded: whole numbers, names and one fraction. The tables go through `count/assembly.py:133-143` to `assembly/index_checks.py`, which tests with them the lists that were stored with the matrices. A wrong table makes these tests compare with the wrong thing.
A line number without a file belongs to the file named last before it in the same item, else to this file.

## Notation (used by all sections)

Cells, places, data, slots, w = q + 2, Λ, blocks (K, n) and active cells are as on the page of `assembly/skeleton.py`. A *port* has a name. Its data lie in several folders ("families"). In a folder, for a cell K, each pair (kind, (a, b)) has a list of the ports that act there; the kind is "w" (trial data) or "u" (test side), and (a, b) is the harmonic. A port is *global* if its name is a tuple that begins with 'R'.

## `is_global_port` (lines 25-27)

Exact. For the printed name of a port it says whether the text begins with a bracket, 'R' and a comma. *Assumption:* the text is what Python prints for the name. *Caller: :328 makes it so; `assembly/index_checks.py:334` uses the same texts.* Every tuple whose first entry is the text R is printed in this way, and no other name is, since all names are tuples (`data/read.py:731-734`). So the answer is the same as that of `is_global` (`cells/columns.py:25-27`), which looks at the tuple itself and is used for the matrices. *Callers:* :216, :253, `assembly/index_checks.py:334`.

## `skeleton` (lines 30-191)

**Assumes.**
- `numbering`, `maps`, `ids` are the outputs of `block_numbering` for one block L with deletions, for the active cells `active`. *Caller: `book_tables` (:353-357) with the function of `count/assembly.py:133`.* Of these it uses what the page of `cells/skeleton_maps.py` concludes in its section `skeleton_maps` (1 to 4) and in `GaugedNumbering.side_ids`, `GaugedNumbering.vertex_ids`: the tables give for each side or corner and each mode the list of numbers by slot, −1 where there is no unknown; the removed pressure moments with their numbers and slots stand in `removed` and `gauge`.
- *The number of a removed ψ.* `vertex_ids` writes −1 over it and does not keep it. The function takes the number of slot 2 at this corner plus 1. This is right because the four numbers of a corner are given one after the other in the order of the slots, and for n = 0 at a corner with r > 0 and z > 0 all four are given. *Caller: `cells/mesh.py:128-133, 170-179` with the options of `cells/skeleton_maps.py:83-89`.*
- `cells` has J for each cell, `Q` the inner degree. *Caller: `count/assembly.py:132-134`; tested again at `assembly/index_checks.py:236, 929`.*
- The mesh has the 2:1 rule, so that a divided neighbour has two finer cells of the mesh at the side. *`Quadtree`, page `cells/mesh.md`.* J ≥ 0 on active cells. *Test in the same run: `assembly/skeleton.py:190`.* There is an active cell; else the call stops (:176).
- `exterior` is empty. *Caller :357 does not pass it.*
- m, Λ and H₀ are those of the run. *Data check: `assembly/index_checks.py:223-227`.*

**Concludes.** Three outputs: `index` (lists), `data` (integer arrays), `plane` (integer arrays). No argument is changed.
1. *Data.* For each number d the arrays give the place, the mode and the slot under which d stands in the numbering, for removed ones the place and slot they had. The kind is 1 for pressure slots, 2 for ψ, else 0. Each number is written exactly once. (If one were left out, its place, mode and slot would be 0; `SkeletonBooking.check_data_slots` would refuse that, because it would be a datum on the axis.) A piece is a whole side or a half side of a cell, its first end smaller than the second.
2. *Blocks.* For each active cell K, in sorted order, and each n = −J_K, …, J_K there is one block. Its data are first the numbers of the matrix columns of (K, n) in their order; `block_size` is their number. For n = 0 the removed data on the boundary of K follow: the pressure moments on the pieces that K sees, and ψ at its corners.
3. *Pieces that K sees* for n = 0: the whole side, or its two halves if the neighbour is finer and at least one of the finer cells is active. This is the rule of the maps (`cells/skeleton_maps.py:208-215`) for n = 0.
4. *Cells.* For an active cell: J, q, Q, the flag 1 for rows, and for each |n| the number of columns of its matrix. For the others: an empty list of modes.
5. *Deletions.* Each removed pressure moment stands once in "p" (vertical) or "pz" (horizontal) with a cell and a side on which it lies. For a horizontal one the side is whole and the cell is off the axis. *Test :145: none is left over.* "psi" has the numbers of the removed ψ.
6. *Plane list.* All data with n ≠ 0 on z = 0: number, mode, slot, r₀, r₁ for a piece, r, −1 for a corner. The flag "keep" is 1.
7. H₀ is written as the exact fraction of its double. The list for the exterior is always the same three lines, with 1/4 + (m−1)², 2, 1/4 + (m−1)² as constants; it is no result of a computation.
8. The rest of `index`: m, Λ, the sorted list of cells; the slots 5(q+1) and 6q+7 of the removed pressure moments; an empty list of copies; whether a table of inner degrees was given.

**Computes.** Copies and lists. One place mixes types: a list of numbers joined with an empty list becomes an array of doubles and is turned back into integers (:143). This is exact for numbers below 2⁵³. *Memory: `datum_key` alone has 32 bytes for each datum, and 2⁵³·32 bytes is about 3·10¹⁷ bytes.*

**Why.** All numbers are whole numbers, except in 7.
- *1.* A number is given only when a side or a corner is asked for the first time for a mode (`cells/mesh.py:135-180`). The new numbers then stand in the list that the table keeps for this place and mode, each in one slot. Afterwards only two kinds of entries are changed to −1: for n = 0 the slot `gauge`[side] of a side, whose number is kept in `removed`[side] (`cells/skeleton_maps.py:76-80`); and slot 3 of a corner in `psi_fixed` (`:87-88` there). So each number below the count is in exactly one of three groups.
 - *It stands in a list.* The loops :49-61 and :64-73 go through all lists and all slots and write place, mode and slot; entries −1 are passed over.
 - *It is a removed pressure moment.* For its side and n = 0 the pair (`gauge`[side], `removed`[side]) is added to the list of the slots (:51-52) and written in the same way.
 - *It is a removed ψ.* Line 78 looks for corners with n = 0, r > 0, z > 0 and −1 in slot 3. At such a corner all four numbers were given, so the −1 comes from the removal. They are four consecutive numbers in the order of the slots, so the lost one is the number in slot 2 plus 1 (:79). Conversely each removed ψ has r > 0 and z > 0, since elsewhere slot 3 had no number.
 - *Kind.* For sides the numbering has kept 1 for the pressure slots and 0 else (:44). For corners line 71 writes 2 at slot 3 and 0 else, line 84 writes 2 for a removed ψ.
 - *Ends.* The names of the sides come from `Quadtree.sides`: a whole side of width ≥ 1, or a half of a side of even width. The numbers are kept with 64 bits; NumPy stops if one does not fit.
- *3.* Line 106 takes the faces with finer neighbours of which none is active. `Quadtree.sides` gives two halves exactly if the neighbour is divided and the face is not among these. So a divided side is halved exactly if one of the finer cells is active. The maps for n = 0 leave a divided side whole exactly if 0 > J for both finer cells (`cells/skeleton_maps.py:209-210`). There J is −1 for a cell that is not active (`cells/skeleton.py:174`) and ≥ 0 for the others: the same rule.
- *2.* The loop :99 goes through the sorted cells and passes over those that are not active; :139-143 make one block for each n from −J to J: the numbers of the columns in their order, and for n = 0 the list of removed data behind them. `block_size` is the length of the first part, for n = 0 too (:142). So the list of a block is never shorter than `block_size`; for n = 0 it is longer by the number of removed data. `IndexState.check_skeleton_cells` relies on this for n = 0, where no line tests the length. The removed data are those on the pieces of 3 (:111-112) and at the four corners (:113-114). `block_offset` has the sums of the lengths, beginning with 0 (:175).
- *4.* Lines 101 and 127-136. The number of columns for |n| is the width of the matrix with this number in `maps`[K] (:134).
- *5.* For each active cell, face and piece of 3 with a removed moment that was not yet placed (:118-121): a vertical piece goes to "p"; a horizontal one goes to "pz" if it is the whole side and i > 0, else it waits for another cell. The entry has the number, the position of the cell and the face. `deletions_placed` prevents a second entry. Line 145 stops the call unless all removed moments are placed. "psi" are the numbers found in the third group of 1.
- *6.* The rows are written in the loops of 1, each together with its datum: at :60-61 for n ≠ 0 on horizontal pieces with z = 0, at :72-73 for n ≠ 0 at corners with z = 0. Nothing is removed for n ≠ 0, so all such data stand in the lists. Without any row the table has 0 rows and 5 columns (:147).
- *7.* A finite double is a fraction with a power of two below, and `Fraction` gives it exactly (*specification*, `Common/Assumptions.md`, section 6). For ∞ or "not a number" the call stops. 1/4 + (m−1)² is computed in fractions (:149).
- *8.* Lines 151-171. No line writes into an argument: the lists of the numbering are only read, and `finer_neighbours` and `sides` make new lists. ∎

**Used by.** `book_tables` (:357). The tables are read by `SkeletonBooking` (page of `assembly/skeleton.py`) and by `assembly/index_checks.py:93-103, 218-271`. Conclusions 2, 4, 5, 6 are tested there again, except the order of the columns. The numbers in the blocks are compared with the lists stored with the matrices at `assembly/index_checks.py:828-844` and for block 0 at :422-432.

**Open.** Nothing.

## `cell_columns` (lines 194-265)

**Assumes.**
- `harmonics` are the pairs (a, b) of the model of K, `hold_modes` the pairs of its cell columns or nothing, `port_families` one entry for each folder: nothing if K is not in it, else the list of names and, for each (kind, harmonic), the list of positions in it. *Caller: `cell_inputs` (:330).*
- A list of positions has one dimension. *Test in the stage `free_count`, on every port file: `checks/free_count.py:116-119` makes one whole number out of each entry and stops if an entry has more than one. `final` reads this stage (`driver/stages.py:77`, `final.py:142`). One number in each row is harmless. A list without entries passes with any shape; it gives the empty set, or NumPy stops when it is joined with others.*
- The positions are those that the matrices use. *Caller: the same file is read there (`data.port_index`, `cells/columns.py:66-82, 169`). Later test: the ports of each stored matrix are compared with this table, `assembly/index_checks.py:832-834`, for block 0 `:654-662`.*

**Concludes.** One output, a dictionary.
1. The sorted harmonics, and the sorted hold modes if there are holds.
2. If the cell has shifts and some folder has ports: `port_names`, all names in the order in which they first occur, each once; and for each harmonic (a, b) that occurs, sorted, one row: a, b, the set of positions in `port_names` of all ports with this harmonic in any folder and of either kind, the number of the last folder that has this harmonic, and whether the kind "w" occurs.
3. *Tests.* No name stands twice in one folder. A name that is not global stands in one folder only. No port is listed twice for one kind and harmonic. A name that is not global occurs only with one kind and one b.

If the cell has no shifts (no harmonic with b ≠ 0), ports are left out. *The matrices leave them out too: `cells/columns.py:66`.*

**Computes.** Sets of whole numbers.

**Why.** Only whole numbers and texts.
- *1.* Lines 201-203.
- *Positions in the common list.* The loop :211 goes through the folders in order. After the test :215 the names of one folder are different. A name not met before is put at the end of `port_names`, and its position is kept (:219-222). So `port_names` has each name once, in the order of first occurrence. The table :223 sends the position of a name in its folder to its position in `port_names`; different positions go to different ones. A position beyond the list stops at :225; a negative one counts from the end, as for the matrices.
- *The lists.* Line 225 gives, for each folder, kind and harmonic, the positions in `port_names` of the ports listed there, in the same number and with the same repetitions. Line 226 replaces a list by an earlier one with the same bytes. Both have 32-bit whole numbers, so they have the same entries. Then `columns_of_mode` has for each kind and harmonic the lists of all folders that have it. `family_of_harmonic` is overwritten by each later folder, so it has the last one. Folders without this cell count in the numbering (:211-213).
- *`union`* returns the sorted set of all entries of some lists. A result is kept under the addresses of its lists. That is safe: `arrays_by_content` keeps all lists until the function ends, so no address is given again, and no list is changed.
- *2.* For each harmonic that occurs, in sorted order, the union over both kinds; the last folder; and whether the kind "w" has it (:258-264). At least one kind has it, so the union is never formed of nothing. Without shifts the loop :211 is empty, `port_names` is empty, and nothing is written.
- *3.* First and second test: :215-217; a name that is known when a folder begins was in an earlier folder, and must be global. Third: for each kind and harmonic the set of all entries has as many elements as the lists have entries together (:239-241), so no entry occurs twice, neither in one list nor in two. Fourth: for each pair (kind, b) lines 244-247 collect all lists of this kind and b, whatever a is. Line 251 adds 1 for each port in their union, once, since the union has different entries. So the count of a port is the number of pairs (kind, b) in which it occurs, and :253 demands that it is at most 1 if the port is not global. ∎

**Used by.** `cell_inputs` (:330). The sets of ports decide at `assembly/index_checks.py:300-356, 805-834` which extra columns each stored matrix must have.

**Open.** Nothing.

## `harmonics_table` (lines 268-307)

Exact. It joins the dictionaries of all cells. Output: one list of all port names, each once; a list of integer arrays, each content once; the list of folders; and for each cell the harmonics, the hold modes, the number of the array that translates its own positions into positions in the common list, and its rows, in which the set is replaced by the number of an array. So nothing of the content is lost. The number of the folder in a row is a place in the list of folders, counted from 0 (:211, 228), so it is ≥ 0. A cell without port names gets neither an array for its positions nor rows (:256, 291-304): without a port table there are no port modes. *Assumptions:* no cell twice: *test :286*; positions are below 2³¹, so that they fit into 32 bits: *memory: a text in Python takes more than 49 bytes and its place in a list 8, so 2³¹ different names would need more than 1.2·10¹¹ bytes in one process.* *Caller:* `book_tables` (:373). *Read at* `assembly/index_checks.py:273-358`, where duplicate names and duplicate modes are tested once more.

## `ranges_of_active_cells` (lines 310-312)

Exact. It returns 0 and, sorted, each block number l ≤ l_* at which the set of active cells becomes smaller: last_block(K) + 1 for the cells with last_block(K) < l_*. A cell is active in block l if l ≤ last_block(K). So between two neighbouring numbers of the list the active set is constant. *Assumption:* last_block(K) ≥ 0. *Test on the same numbers: `assembly/index_checks.py:85`.* *Caller:* :353. The list must contain the one that is formed at `assembly/index_checks.py:87-90`, else that stops. The same formula stands at `count/conformity.py:31-34`.

## `cell_inputs` (lines 315-330)

Exact. For one cell it reads the hold modes (the union over the three kinds of hold data), the harmonics of the model, and from each folder of ports that has this cell the names, printed as text, and the positions, and hands them to `cell_columns`. *Assumptions:* the readers give the modes, names and positions that stand in the files, the same as the readers used for the matrices. *Called functions: `Data.model`, `Data.hold`, `Data.port_index`, on the page of `data/read.py`.* That the files are those with the right check sums: see `book_tables`, Assumes and Why. Different names are printed differently: names are tuples of texts and whole numbers. *Caller: `data/read.py:731-734`.* *Caller:* :341.

## `book_tables` (lines 345-373)

**Assumes.** `numbering_of(L)` gives the numbering of block L with deletions; the other arguments are the cells with J, shifts and boxes, the degrees, m, Λ, H₀, l_*, the data. *Caller: `count/assembly.py:131-135`, from the same `leaf_setup_of` that the matrices use.* The model, hold and port files that are read here have the contents that the list of files of the run records for them; the unit of this stage does not list them (see Why). *Taken for granted ([glue]: `Audit/Common/Assumptions.md`, section 8, N27).*

**Concludes.** Two outputs. The first is a dictionary: for each number in `ranges_of_active_cells` the three tables of `skeleton` for this block and its active cells. The second is the table of `harmonics_table` for all cells and all folders. It is the same with one process or several: the cells are put into sorted order at :373.
The tables are formed anew in the stage `assembly`. They are not the ones with which the matrices were made. That both agree is tested: the unknowns, order included, at `assembly/index_checks.py:366-371, 415-432, 794-844, 1387-1396`.

**Computes.** Nothing itself.

**Why.** By reading.

*The unit of the stage `assembly` does not list the model, hold and port files that it reads.* With more than one worker `cell_inputs` runs in child processes (:366-367). The caller asks for min(8, number of processors) workers (`count/assembly.py:135`), so this is the usual case. The set of opened files (`data/read.py:76, 91-93`) then grows only in the children, and `_cell_inputs_of` (:340-342) does not hand it back; `cells/columns.py:166-188` does. The parent process reads only the names in the folders of ports (:360-361), and no other line of this unit opens these files. The list of the unit is made in the parent (`driver/worker.py:302-307, 381`). *Who relies on it:* the test "no data file was read with two contents" (`final.py:322-323`), which does not see this reading. *Example:* a port file has another content while this function runs, and the old one before and after. *Can the run reach it:* the names are missing in every run with more than one worker. It does harm only if a file is changed during the run; `Assumptions.md`, section 8, N9, excludes that it is changed and changed back. Harmonics, columns and hold columns that differ from the lists stored with the matrices are refused in any case (`assembly/index_checks.py:798-834, 911-919`; for block 0 `:609-671`, `check_block0_columns`). So the leaves would have to read the same changed content. *What settles it:* the check sums of all data files after the run. Until then it is taken for granted ([glue]: `Audit/Common/Assumptions.md`, section 8, N27).

**Used by.** `count/assembly.py:133-135`. In the self-test `checks/selftest_stage.py:1952, 3176`.

**Open.** Nothing.

## Other functions

| function | lines | class | remark |
|---|---|---|---|
| `skeleton.degree_of` | 96-97 | part | the inner degree of a cell from the table, or q + 2 without a table; in `skeleton`. That there is a table is demanded at `assembly/index_checks.py:929` |
| `cell_columns.union` | 232-237 | part | the sorted union of some lists of positions; in `cell_columns` |
| `harmonics_table.table` | 276-283 | part | the number of an array with this content; in `harmonics_table` |
| `_set_readers` | 336-337 | glue | gives the readers of the data to a worker process |
| `_cell_inputs_of` | 340-342 | glue | the cell together with `cell_inputs` of it |
