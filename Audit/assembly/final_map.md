# assembly/final_map.py

Each block l = 0, …, L has its own list of unknowns. Many unknowns of two blocks are the same number, up to a sign or a complex conjugate. This file finds out which. It writes every unknown as ± a *final variable*. `assembly/final_system.py` then adds the matrices of all blocks in the final variables and counts negative directions. The file handles whole numbers, names and lists. Nothing is rounded.
**Plane data.** A mode (n, l) is the factor exp(i(2π(2l−n)τ + nmφ)). For n ≠ 0 and a *place* d = (slot, a, b) on the plane z = 0, x(n, l; d) is a complex number: a moment of the field on the side from r = a to r = b, or, if b = −1, a value at the corner r = a. Here a, b are whole numbers in units of the finest mesh width. Block l ≥ 0 stores some of these data and numbers them by g.
**Two identities.** The field is real, and the flip (φ, z) → (−φ, −z) changes it only by signs. So (I) x(−n, −l; d) = conj x(n, l; d) and (II) x(n, l; d) = s(d)·x(−n, l−n; d), with the sign s(d) of `plane_sign`.
**Columns.** Further unknowns are real numbers κ_i, ζ_i and the amount η_p of each *port* p (an extra function that several cells share). η_p is real for a *real port*, else complex. A column with sign −1 carries conj η_p.
**Keys and rows.** A *key* names a number: x(n, l; d), κ_i, ζ_i, η_p, or a *copy* of the port p, whose true value is conj η_p. A final real variable is (key, 0), the real part, or (key, 1), the imaginary part. A *row* (key, part, ε), ε = ±1, reads ε times this variable. A *dead* row reads 0. Two rows are *right* for a complex number if they read its real and its imaginary part whenever (I) and (II) hold and the variables have their true values.
A line number without a file belongs to the file named last before it in the same item, else to this file. A failed test ends the stage: `driver/ranks.py:38-39` only passes the failure on, `driver/worker.py:401-409` only records it. So nothing of a failed call is used.

## `representative` (lines 25-29)

Exact. For whole numbers n, l it returns (n, l, 1) if l > 0 or if l = 0 and n ≥ 0; otherwise (−n, −l, −1). So it chooses exactly one of the modes (n, l) and (−n, −l), always one with l ≥ 0, and the third number says whether it is the given one. By (I), x(n, l; d) is the number of the chosen mode if the third value is 1, and its conjugate if it is −1. *Assumption:* n, l are whole numbers. *Caller: they come from 64-bit integer tables, `assembly/final_system.py:353`, or from Python integers.* *Callers:* `assembly/final_map.py:97, 162, 165` and `assembly/final_system.py:373`. A second function with the same name and rule is at `assembly/index_checks.py:28-32`.

## `plane_sign` (lines 32-39)

Exact, but written like a contract, because an error in this table would look plausible.

**Assumes.** w = q+2, q the degree.
- The slot is one of 0, …, 6q+7 for a side, and one of 0, 1, 2 for a corner. *Data check: `assembly/skeleton.py:266, 273` with `:276` (which slots exist for n ≠ 0) and `:433-441` (the plane list has exactly these data); the lists of the blocks are compared with it at `assembly/index_checks.py:368-371` (block 0) and `:1387-1396` (the others).* The function does not test the slot itself. A side slot that is too large gives +1.
- The second argument is true for a side and false for a corner. *Caller :96, which passes b ≥ 0; data check `assembly/skeleton.py:439`: b = −1 for corners. For a side b is its right end, so b > 0.*
- The slots mean what the table below says. *Caller: `skeleton_layout`, `cells/cell_geometry.py:129-140`, fixes the order; `:546-555` uses it on the lower side; `cells/skeleton_maps.py:112-133` carries it to the numbering slot by slot, and `cells/skeleton.py:149-157` makes the plane list from it.*
- The moments in one slot are taken with the same real function of r for all modes. *Same callers: Legendre polynomials on the side.*

**Concludes.** One whole number s(d) = ±1. No other output. For every real field that keeps its form under the flip, (II) holds with it.

| slots of a side | quantity | s(d) |
|---|---|---|
| 0 to w−1 | v_r | 1 |
| w to 2w−1 | v_φ | −1 |
| 2w to 3w−1 | v_z | −1 |
| 3w to 3w+q | ∂_z v_r | −1 |
| 3w+q+1 to 3w+2q+1 | ∂_z v_φ | 1 |
| 3w+2q+2 to 3w+3q+1 = 6q+7 | pressure | 1 |

At a corner, slots 0, 1, 2 are v_r, v_φ, v_z with 1, −1, −1. Slot 3 (stream function) gives 1. It exists only for n = 0 (`assembly/skeleton.py:273`), so it is never asked for here.

**Computes.** The table.

**Why.** The flip turns (v_r, v_φ, v_z) at (r, φ, z) into (v_r, −v_φ, −v_z) at (r, −φ, −z) and leaves the pressure. A derivative in z gets one more sign. The coefficient at azimuthal number n goes to −n. The time number 2l−n stays, so l goes to l' with 2l'+n = 2l−n, that is l' = l−n. At z = 0 both sides are read at the same point.

**Used by.** `Identification.datum` at :96. The table stands a second time at :253-255 in `check_identification` and a third time at `assembly/skeleton.py:45-55`, used by `assembly/index_checks.py:268-269`; these are compared, so a slip in one of the three is found. (`cells/block_zero.py:31-39` has a fourth copy for block 0.) A wrong meaning of the slots would be the same in all of them, so the third assumption carries weight.

**Open.** Nothing.

## `is_free` (lines 42-43)

Exact. It is true for the kinds ζ, η (complex port), η of a real port, and copy of a port. It is false for κ, for plane data and for the multipliers χ. *Assumption:* the argument is one of the names of lines 13-19. *Test :124-127 and :182; the other keys are made in this file.* An unknown name would give false. *Callers:* `assembly/final_system.py:454, 456, 547, 549, 587, 690` count with it the free variables, that is the number b. The final test compares the number of negative directions with b. A kind wrongly called free would make b too large and the test too weak. But PASS also needs that b equals the number that `assembly/index_checks.py:1569-1581` counts in another way (`assembly/final_system.py:610, 614`).

## `_real_parts` (lines 46-50)

Exact. **Assumes.** s = ±1 and c is 1, −1 or 0. A number x satisfies x = s·y if c = 1, x = s·conj y if c = −1, and x = y = s·conj x if c = 0, where y is the value of the key. *Caller: :136 and :167 with the output of `Identification.datum`; :200 with s = c = 1, x = y; :206 with s = 1, c = −1, x = conj y.*

**Concludes.** Two rows that are right for x. For c = ±1 they are (key, 0, s) and (key, 1, s·c). For c = 0 and s = 1, x is real: the second row is dead. For c = 0 and s = −1, x is imaginary: the first row is dead, the second is (key, 1, 1).

**Open.** Nothing.

## `Identification.__init__` (lines 72-92)

This function is exact. It is the central object of the file, so it has a full contract.

**Assumes.**
1. `plane` gives for each block l a list of whole numbers (g, n, slot, a, b): the numbers and places of plane data of block l. The unit of a, b is the same in all blocks. *Caller `assembly/final_system.py:352-361`. Data check: `assembly/index_checks.py:368-371` for block 0, `:1387-1396` for the others, against the lists tested at `assembly/skeleton.py:424-441`; one mesh for all blocks: `assembly/index_checks.py:223-242`. These checks read the lists of the index; the root carries a copy of the same lists, `count/tree_stage.py:286, 306` with `elimination/block.py:404`.* In one list the numbers g are all different. *Same data checks, with `assembly/skeleton.py:433`.*
2. No datum stands twice in one list, none has n = 0, and there is one list for each l = 0, …, L. *Tests :78 and :81.*
3. The group bounds are 0 = a₀ < … < a_r ≤ L+1, and there is one real group for each of a₀, …, a_(r−1). *Test :83. The caller allows only one group (`assembly/final_system.py:338`); the certified run has [0, 1], so block 0 alone (`count/assembly.py:26, 126`).*
4. For the real group: the list `kept`, the lists of column numbers with names, the ports, the real ports, and the number of unknowns. *Caller `assembly/final_system.py:392-394`. What they must satisfy stands at `Identification._real_rows`.*
5. `columns` gives for each other block its columns (kind, name, c), in the order of the matrix. The same name means the same number in all blocks. *Caller `assembly/final_system.py:396`, from `cells/columns.py:254-264, 288`. Data check `assembly/index_checks.py:814-822`; for block 0 `:629-632`.*
6. The amount of a real port is real. *Data check: real ports are those that act on block 0 or are global, `assembly/index_checks.py:343-356`; the kinds of the columns agree with this, `:818` and `:632`.* That these amounts are real is part of the choice of the trial functions, not a result of a computation (pages of `cells/columns.py` and `checks/free_count.py`, first lines).
7. The keys of the global leaf are κ_i and ζ_i. *Test :182.*

The checks in `assembly/index_checks.py` are later tests (`Audit/Common/Words.md`, section 4). They run after the object is made for the first time and before any matrix is added (`count/assembly.py:130, 143-144, 150`). Those cited here do not use this object, so there is no circle. The last stage makes the object again and compares its table (`assembly/final_system.py:670`).

**Concludes.** It returns nothing. It sets these fields.
- `first_complex` = a_r, the first block outside the real group. `first_independent` = l₁ = max(a_r, ⌊N/2⌋+1), N the largest |n| in all lists (at least 1). For l ≥ l₁ no datum has n = 2l.
- `real_blocks[l]` for a_r ≤ l < l₁, l ≤ L: two rows for each unknown. `real_groups[a]`: one row for each entry of `kept`.
- `C[l]` for l₁ ≤ l ≤ L: for each unknown a pair (key, ±1). `X`: for each key in `C` either nothing or two rows.
- `ties`, `glob`, `passive`; `copied` and `copied_set`, the ports that occur with both signs.
- Working data: `stored`, `rows`. Inputs, stored unchanged: `q`, `L`, `bounds`, `plane`, `groups`, `columns`.

What is true of them:
1. **Every row is right.** Take numbers x, κ, ζ, η with (I), (II) and the true values of the variables. Then every row of `real_blocks`, `real_groups` and `glob` reads the right part of its unknown. In `C[l]`, unknown j is s_j·y_j, y_j the value of the j-th key. Here the values are x(n, l; d), or conj x(n, l; d) for a key with the added word "conj", or κ_i, ζ_i, η_p, or conj η_p for a port key with sign −1. Where `X` has rows for a key, they are right for y.
2. **Order.** The rows follow the order of the unknowns: for l ≥ a_r first the plane list, then the columns; for the real group the list `kept`.
3. **Each number once.** `passive` is the set of all keys that occur in `real_blocks`, `real_groups`, `glob` or `ties`. (κ, ζ or a real port that occurs only in blocks l ≥ l₁ is not in it, but it gets real rows in `X` all the same. The list `passive_keys` at `assembly/final_system.py:417` is another one: the keys of `X` that have rows. It has these keys too, and it lacks the keys that occur in real rows only.) A key for which `X` has no rows stands for one complex unknown that occurs in no real row. So it belongs to the complex stage alone, and all other variables to the real stage alone.
4. **The free variables.** Counted in real variables over both stages (a complex unknown is two), there is one for each ζ_i that occurs, one for each real port, two for each complex port, and two for each copied port.
5. All processes make the same lists in the same order. No order is taken from a set; the one list made from a set is sorted (:111). The order of the keys in `X` is used for `passive_keys`.

If two partners are not both stored, no identity is used. Then there are more variables than needed. This makes the final test harder and never wrong.

**Computes.** The tests, l₁, then the four functions called at :89-92.

**Why.** 1 and 2 are the contracts of the four functions. For l₁: n = 2l gives l ≤ N/2 < l₁. For 3: :184-185 collects `passive` from all real rows, and `Identification._complex_variables` looks each plane datum and each complex port up in it. For 4: each name has one kind (:175); a complex port that is not passive occurs with one sign only, since otherwise it would be copied and in a tie; a passive one has both parts.

**Used by.** `assembly/final_system.py:398`. The fields are used at `:400-417, 421-423, 428-468, 488-523, 540-541, 674-690, 710-712`.

**Open.** Nothing.

## `Identification.datum` (lines 94-102)

This function is exact. It decides which numbers of two blocks are one, so it is written like a contract.

**Assumes.**
- (n, l; d) is stored in block l, n ≠ 0, and (n, l) is its own representative. *Caller :128, with l ≥ a_r ≥ 1, and :164, after the test :162. n ≠ 0 by the test :78.*
- `stored[l']` is the full list of block l' for all l' ≤ L. *Filled at :76-81 before the first call.*
- s(d) is right: contract of `plane_sign`.

**Concludes.** It returns (key, s, c) and changes nothing. The key names a datum that is stored in its block. If (I) and (II) hold and y is the value of the key, then x(n, l; d) = s·y for c = 1, and = s·conj y for c = −1. If c = 0, then n = 2l, the key is the datum itself, and x = s·conj x. Two stored data that are partners get the same key. For c = −1 the block of the key is at most n/2 ≤ l.

**Computes.** The *partner* is (n', l', c) = `representative`(−n, l−n) at the same place.
- Partner = (n, l): the result is (own key, s(d), 0).
- l' > L, or the partner is not stored, or (l, n) comes before (l', n') in the order of pairs: (own key, 1, 1).
- Else: (key of the partner, s(d), c).

**Why.** By (II), x(n, l; d) = s·x(−n, l−n; d). If c = −1, (I) turns this into s·conj x(n, n−l; d). The partner of the partner is the datum itself, for l = 0 too, since there n > 0. So of two stored partners exactly the smaller one keeps its own key. The case n' = n, l' = l needs c = −1 because n ≠ 0, hence l = n−l. For c = −1 and another partner, l' = n−l and l' ≤ l, so l' ≤ n/2.

**Used by.** `Identification._complex_rows` :128, `Identification._real_rows` :164.

**Open.** Nothing.

## `Identification._column_parts` (lines 113-116)

Exact. **Assumes.** The kind is κ, ζ, real port or complex port, and c = ±1, with c = 1 unless the port is complex. *Test :124-127, before both calls (:136, :211).* `copied_set` is complete. *Set at :120.*

**Concludes.** Two rows that are right for the column: κ_i, ζ_i or η_p of a real port in the first row, and a dead second row; for a complex port the variables (η_p, 0) and (η_p, 1) with signs 1 and c, so η_p for c = 1 and conj η_p for c = −1. If the port occurs with both signs somewhere and c = −1, the rows are instead both parts of the copy, with sign 1. They are right because the true value of the copy is conj η_p. A certified run has no copies (`checks/clauses.py:811-813`).

**Open.** Nothing.

## `Identification._complex_rows` (lines 118-137)

Exact. **Assumes.** Items 1, 2, 5, 6 of `Identification.__init__`, the contracts of `Identification.datum`, `_real_parts` and `Identification._column_parts`. *Caller :89.*

**Concludes.** It sets four fields.
- `copied`, `copied_set`: the complex ports that occur with sign 1 in some block and with sign −1 in some block. All blocks l ≥ a_r are searched (`Identification._copied_ports`, :104-111).
- `rows[l]` for a_r ≤ l ≤ L: for each plane datum, in the order of the list, the result of `Identification.datum`; then each column, in order.
- `real_blocks[l]` for a_r ≤ l < l₁, l ≤ L: two rows for each of these unknowns, right for it, in the same order.

It stops unless in each block no column stands twice, each kind is one of the four, c = ±1, and c = 1 for all but complex ports (:124-127). A block without a list of columns stops the run too.

**Open.** Nothing.

## `Identification._real_rows` (lines 139-176)

This function is exact. The old notes call it doubtful, because it takes numbers apart; so it is written like a contract.

**Assumes.** For the real group of the blocks a₀ ≤ l < a₁, with N unknowns per block (without columns):
- Unknown t of the root is either a named column, or t = 2((l−a₀)·N + g) + p: part p of datum g of block l. *Caller `assembly/final_system.py:392-394`; test `:369-381`: the list `kept` consists of exactly these numbers and then the columns. For block 0 the number 2g+p is made at `cells/block_zero.py:266-278`; data check `assembly/index_checks.py:569-579`.*
- The numbers of the columns are all different and different from the numbers of the data. *Data check `assembly/index_checks.py:1255-1265`.*
- A column list has a name (κ, ζ, real parts of ports, imaginary parts of ports) and for each column an index u: the number i of κ_i, ζ_i, or the place of the port in the list `ports`. *Caller `cells/block_zero.py:287-295, 370-376`; data check `assembly/index_checks.py:629-634, 640-641`.*

**Concludes.** It sets one field. `real_groups[a₀]` has one row for each entry of `kept`, in this order. The row reads the real part (p = 0) or the imaginary part (p = 1) of the datum, or the named real number. No row is dead. If the function does not stop, then also:
- all blocks of the group have the same plane list (:146);
- each kept datum is a representative, has n ≠ 2l, and its partner lies outside the group (:162, :165);
- a complex port of the group has both parts, a real port only the first (:169);
- each port has one kind, real or complex, in all blocks together (:175).

**Computes.** Division of t with remainder; the row of the datum from `Identification.datum` and `_real_parts`, of which part p is taken. `_named_column` names the columns; another name than the four stops the run, and so does an unknown g. For block 0 the row of a datum is always its own variable with sign 1: the partner (n, n) of (n, 0), n > 0, comes later.

**Why.** t // 2 = (l−a₀)·N + g with 0 ≤ g < N gives back l and g, and t mod 2 gives p. (With block 0 alone, g ≥ N would give a block above 0, and :162 or the unknown g would stop the run.) The rest is `Identification.datum`. Since n ≠ 2l, neither row of `_real_parts` is dead.

**Used by.** `Identification.__init__` at :90.

**Open.** Nothing.

## `Identification._ties_and_passive` (lines 178-185)

Exact. **Assumes.** `copied`, `real_blocks`, `real_groups` are set. *Caller: the order of :89-91.*

**Concludes.** It sets three fields.
- `ties`: for each copied port and each part p a triple of rows: (η, p) with sign 1−2p, (copy, p) with sign −1, (χ, p) with sign 1, χ a new multiplier. The tie stands for the condition (1−2p)·η^(p) − copy^(p) = 0. It says copy = conj η, so it holds for the true values. In a certified run the list is empty (`checks/clauses.py:811-813`).
- `glob`: one row with sign 1 for each key of the global leaf, in its order. *Test :182: only κ and ζ.*
- `passive`: the set of all keys that occur in `real_blocks`, `real_groups`, `glob` or `ties`.

*Users:* `Identification._complex_variables`; `assembly/final_system.py:510, 522-523, 540-541, 563-567, 710`; `last_front_table`, `assembly/final_map.py:341-342`.

**Open.** Nothing.

## `Identification._complex_variables` (lines 187-212)

This function is exact. It separates the two stages, and the old notes call it doubtful; so it is written like a contract.

**Assumes.** `rows`, `copied_set` and `passive` are complete. *Caller :92, after the three others.*

**Concludes.** It sets `C` and `X`, for the blocks l₁ ≤ l ≤ L (none if l₁ > L).
1. `C[l]` has one pair (key, s) for each unknown, in the order of `rows[l]`. The unknown is s times the value of the key. For a datum with c = 1 the key is that of `Identification.datum`. With c = −1 it is that key with the word "conj", and its value is conj x. For a column the key is (kind, name, c) and s = 1.
2. `X[key]` is empty exactly for a plane datum that occurs in no real row, and for a complex port that occurs in no real row. Such a port has only one sign in all blocks, so it has only one key.
3. Otherwise `X[key]` has two rows that are right for the value of the key. κ, ζ and real ports always have rows, the second one dead.
4. No key stands twice in one block. A plane key stands in at most two blocks.
5. Keys are made of words, Python integers and the port names, put together in tuples. So their text can be read back as the same key (`assembly/final_system.py:419-423`, `checks/side_conditions.py:483-484`).

**Computes.** A choice by cases. It stops if a datum with n = 2l occurs (:197), or if a conjugated datum is not passive or lies in a block ≥ l₁ (:202).

**Why.** 1 and 3 follow from `Identification.datum`, `_real_parts` and `Identification._column_parts`. For 2: a port with both signs is in a tie, hence passive. For 4: two data of one block have the same key only if they are partners in this block; then n = 0 or n = 2l, and both are excluded; and only a datum and its partner share a key. The two tests cannot fail if the lists are right: for c = −1 the key lies in a block ≤ n/2 < l₁, so it has real rows there.

**Used by.** `Identification.__init__` at :92; `C` and `X` in both stages, `assembly/final_system.py:428-431, 440, 454-468, 493, 690`. The statement "in at most two blocks" is tested again at `assembly/final_system.py:449`.

**Open.** Nothing.

## `Identification.block_rows` (lines 214-225)

Exact. **Assumes.** a_r ≤ l ≤ L. *Callers :307 and :335, the second with the blocks of `assembly/final_system.py:343-345`.*

**Concludes.** A list with two rows for each unknown of block l: row 2j reads the real part of unknown j, row 2j+1 its imaginary part, in the order of the unknowns. For l < l₁ it is `real_blocks[l]` itself, not a copy; no caller changes it. For l ≥ l₁ it puts `C[l]` and `X` together: the rows of `X[key]` with their signs times s, or (key, 0, s) and (key, 1, s) if there are none. This is what the two stages do one after the other (`assembly/final_system.py:468`, sign s; `:493`, rows of `X`). So the list describes the final system, although no stage calls this function.

**Open.** Nothing.

## `check_identification` (lines 228-325)

This function is exact. It tests, by another way, that the object uses all identities (I), (II) between plane data and no other ones.

**Assumes.**
- `ident` was made from the same plane lists, bounds, L and groups. *Caller `assembly/final_system.py:398-401`.*
- The real group is block 0 alone. *Caller `count/assembly.py:26, 126`.* For a larger group the function also works, but conclusion 2 would leave out the data whose partner lies inside the group.
- For block 0 the list contains (−n, d) with each (n, d). *Test :268.*
- The labels do not change any more after eight rounds. *Test :288. In fact one round is enough.*
- The slot is right for the table at :253-255. *A side slot above 6q+7 stops the run; else as at `plane_sign`.*

**Concludes.** It changes nothing. It returns a whole number or stops. If it returns: call (n, l; d) *present* if it is stored in block l, or for l < 0 if (−n, −l; d) is stored in block −l. Let F be the real vector space of all families of complex numbers x(n, l; d), one for each present datum, that satisfy (I), and (II) wherever both sides are present.
1. For each family in F one can give each plane variable one value such that all rows for plane data are right, in the blocks l ≥ 1 and in the list `kept` of block 0. A row is dead exactly if this part is 0 for all families in F.
2. This map from F to the real vectors on the plane variables is one to one and onto. So no identity is missing, none is too much, and each present datum is read by each block that stores it.
3. The returned number is the number of plane variables, the real dimension of F.

Columns are not looked at. They are compared in `check_final_keys`, `assembly/index_checks.py:1398-1428`, together with all plane rows. The caller can switch this function off; then the outcome of the last stage is not PASS (`assembly/final_system.py:614-615`).

**Computes.** A *node* is (l, r, p): |l| ≤ L, r a pair (n, d) of the lists with both signs of n, p the part. Let r⁻ = (−n, d).
- t₁(l, r, p) = (−l, r⁻, p) with sign 1−2p. This is (I).
- t₂(l, r, p) = (l−n, r⁻, p) with sign s(d), if both are present; else t₂ keeps the node, with sign 1. This is (II).
- Start with label = own number and sign 1. Eight times, for t₁ and then t₂: where the label of the image is smaller, take it and multiply the signs.
- A label is *zero* if at some node with this label the signs contradict the map.
- Each real row of the object is compared with its node: dead if and only if the label is zero; else one variable for each label, one label for each variable, and a fixed product of signs.
- For each present node whose label is not zero, the number of rows seen must be 1, or 2 if the partner is present in another block.

**Why.** A family in F is a real function f on the present nodes with f = sign·f∘t for both maps. t₁ and t₂ commute and are their own inverses, so an orbit has at most 4 nodes, and each step keeps f(node) = sign·f(label). If the signs contradict a map, f = 0 on the orbit. Otherwise f may take any value there. The comparison gives each such orbit one variable, and the last count shows that each present orbit is seen.

**Used by.** `assembly/final_system.py:400`. The number is stored as `map_checked` (`:712`); `count/assembly.py:156` and `count/count.py:59` demand that it is there and > 0. It runs for the table and in process 0 of the later phases (`assembly/final_system.py:657, 662`); all processes make the same object.

**Open.** Nothing.

## `last_front_table` (lines 328-349)

This function is exact. It writes down, in whole numbers, what the last stage will add, so that `assembly/index_checks.py` can compare it with a table made from the definitions.

**Assumes.**
- `ident` belongs to these roots, and its rows follow the order of `kept`. *Caller `assembly/final_system.py:398-402`, after the tests `:379` and `:386`; conclusion 2 of `Identification.__init__`.* For blocks l ≥ 1 the lengths are tested again at `assembly/final_map.py:337`.

**Concludes.** It returns five arrays and changes nothing.
1. `K` has one line for each real row of each root: (−1−a, t, 0, v, ε) for entry t of `kept` of the real group a, and (l, number of the unknown, part, v, ε) for a block l. v is the number of the real variable: equal numbers mean equal variables. A dead row has v = −1, ε = 1. These are exactly the rows that the stages use: `real_groups` directly, the blocks as said at `Identification.block_rows`.
2. `tie` has one line (v, 1−2p, v', −1) for each tie, v the variable of η, v' that of the copy. If η does not occur in a root, the line is (−1, 0, −1, 0), and the later comparison fails. If only the copy is missing, the run stops.
3. `glob` is 1 if the caller had a global leaf, else 0.
4. `scale` names the summands with a factor: 1 for the real group, 2 for each block. These factors are written here as constants. They are not taken from the stage, whose factors stand at `assembly/final_system.py:577, 579`. So `scale` shows only the list of the blocks.
5. `beta` is the stored number β of each real root, 0 if there is none. Nobody reads it, except for the comparison of whole tables.

**Computes.** Variables are numbered in the order in which they first occur.

**Why.** Read off from the loops and from `Identification.block_rows`.

**Used by.** `assembly/final_system.py:402`, which adds the array `pt`. The table goes to a file (`:658`), is compared by the later phases (`:670`), and is read through `assembly/index_layout.py:303-311` by `check_final_keys` and `check_final_scale` (`assembly/index_checks.py:1398-1441`).

**Open.** Nothing.

## `plane_credits` (lines 352-367)

This function is exact: it compares stored doubles and rounds nothing. A *credit* is a quadratic form in moments of v_z on z = 0. It is paid from positive terms of the partner mode, which has l' > L and is in no block. That these terms are not used up twice is tested at `assembly/index_checks.py:1529-1542`, not here.

**Assumes.** A patch is (n, l, segments, H, Λ) with two square matrices of doubles.
- The matrix H+Λ is at most the exact credit of the patch. *Caller `assembly/final_system.py:403`, with the file written at `plane/patches_stage.py:101-116`. Two independent tests conclude it for the very doubles: the function `check_patch` of `plane/check_bernstein.py:41-126` and the one of `plane/check_dual.py:79-221` (pages `Audit/plane/check_bernstein.md`, `Audit/plane/check_dual.md`). One of them would be enough. Both verdicts are demanded before the matrices are stored (`plane/patches_stage.py:95-96`; `Audit/plane/patches_stage.md`, `run`, conclusion 1), and `run` and `merge` there store the tested matrices bit for bit.* Both conclusions are meant for finite entries of H and Λ, and neither test asks for that. This function does, at :363-365; see conclusion 3.
- Row σ(q+2)+j of H belongs to segment σ and the Legendre polynomial of degree j. *Caller: `plane/check_dual.py:154-157`, with the segments in the order of the cells (`plane/patches_stage.py:65`).*
- The ends of the segments are in the units of the plane lists. *Data check `assembly/index_checks.py:1520-1527, 1539`. Also `assembly/final_system.py:405-411`: each key must be an unknown of block l.*

**Concludes.** It returns a table: block l ↦ list of (keys, H, s), the patches in the order of the input. No input is changed. For each patch:
1. The keys are x(n, l; d) for the slots 2w to 3w−1, w = q+2, on each segment: the moments of degree 0 to q+1 of v_z. They are all different, there is at least one, and row i of H belongs to key i.
2. n < 0 and l ≤ L < l−n. So the partner (−n, l−n) is in no block, and by `Identification.datum` each key is its own variable with sign +1.
3. H is a square matrix of finite doubles, exactly symmetric. s is a vector of finite doubles ≥ 0, and Λ = −diag(s) exactly. So H+Λ = H − diag(s) as exact matrices.

"Not a number" and infinity do not pass: :363 and :364 ask for finite numbers in H and on the diagonal of Λ, and off the diagonal "not a number" counts as different from 0. An empty list of patches gives an empty table.
Not tested here: that the credit is true (first assumption), and that l ≥ l₁ (`assembly/final_system.py:406`).

**Computes.** Names, and comparisons of doubles. The sum of s_i and Λ_ii is 0 in doubles only if it is 0 exactly.

**Why.** Read off from the tests :358-365. Item 2: `representative`(−n, l−n) = (−n, l−n, 1), since l−n > L ≥ 0.

**Used by.** `assembly/final_system.py:403`. The table is used at `:405-416, 434-441, 462-465`.

**Open.** Nothing.

## Other functions

| function | lines | kind | what it does |
|---|---|---|---|
| `_named_column` | 53-58 | part of `Identification._real_rows` | row of a named column of the real group: κ_u, ζ_u, or a part of the port number u, with sign 1 |
| `_ints` | 61-62 | glue | turns a line of a table into Python integers |
| `Identification._copied_ports` | 104-111 | part of `Identification._complex_rows` | complex ports that occur with both signs, sorted by their text |
| `check_identification.node` | 262-263 | part of `check_identification` | number of a node: 2((l+L)M + r) + p, M the number of pairs r |
| `check_identification.present` | 270-271 | part of `check_identification` | whether a datum is present, for l < 0 by its conjugate |
| `check_identification.tie` | 296-303 | part of `check_identification` | compares one row with its node and counts it |

No function of this file is without a caller.
