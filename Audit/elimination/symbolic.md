# elimination/symbolic.py

A large symmetric matrix is a sum of small ones, the *leaves*. Each leaf belongs to a cell and has a list of unknowns. This file plans the elimination: in which order the unknowns are eliminated, and which small matrices (*fronts*) are formed on the way.
It uses only the lists, never the entries of a matrix. All numbers are whole numbers, except that one comparison (:72) uses the rounded product of `lazy` and a length; it decides only whether a front is formed now or later.
The plan is a proposal. The function `check_elimination_order` (`assembly/index_checks.py:1616-1675`) tests it from the lists alone. But for the trees of the blocks that test runs only after the elimination, so the elimination itself relies on the properties below.
Read a second time on 29 December 2026: the section against the source, the proof done again, the suppliers at their lines. The second reader also ran the function on 19,282 small random cases (at most 5 cells and 13 unknowns, with and without stages, two values of `lazy`) and compared conclusions 1 to 6 and the renumbering in 7 with a separate program: no difference. This is evidence, not proof. The trees and leaves of the data were not looked at.

## `symbolic_fronts` (lines 35-122)

**Assumes.**
- `leaves` is a list of (cell, key, numbers of unknowns). The numbers are whole numbers ≥ 0. *Caller: `elimination/block.py:206`, from the index of the block (`count/tree_stage.py:193`); compared later with a new computation, `assembly/index_checks.py:383-432, 826-845`. `assembly/final_system.py:429-441, 525-528` and `checks/side_conditions.py:504-514` count them from 0.* A negative number would be counted from the end by NumPy and is not found here.
- `tree` is a binary tree: a node is a list of two trees, an end is the name of a cell. *Caller: `count/tree_stage.py:182` with `:36-51`; `assembly/final_system.py:446-448, 529-531`; `checks/side_conditions.py:519-521`.* A third entry of a node would be passed over at :29-30; then :118 stops, because its cells are missing.
- `stage`, if given, has a number for each unknown. *Caller: `count/tree_stage.py:185` for block 0, `assembly/final_system.py:544`.*
- Fewer than 2⁴⁰ leaves. *Memory: one word of 8 bytes for each leaf would need 8·10¹² bytes.*
- At least two leaves, or some leaf with an unknown that is not kept. See "The empty case". *Later test, `assembly/index_checks.py:1669-1670`, for all callers but `checks/side_conditions.py:522`, which only takes the sizes of the fronts. If no leaf has an unknown, line 45 stops with an error.*

Tested here, each failure stops the call: the numbers in one leaf are different (:48); each kept unknown is given once and occurs in a leaf (:50); each end of the tree is a cell with leaves, and none stands twice (:90); the leaves of one cell have different keys (:93); every leaf is used, once (:118); what is left at the end is exactly the set of kept unknowns (:119); every unknown that occurs has a place (:121).

**Concludes.** Two outputs, the list of fronts and the array `rank`; the arguments are not changed. A front is (places, k, parts). Let N be the number of unknowns that occur.
1. `rank` maps the unknowns that occur one to one onto 0, …, N−1. For a number up to the largest one that does not occur it is −1. The kept unknowns have the last places, in the order of the list `kept`.
2. The places of a front are different and strictly increasing. Its first k places are its *pivots*, the unknowns eliminated in it.
3. The parts of a front are leaves and **earlier** fronts. Its unknowns are exactly the unknowns of its leaves and those that its earlier fronts have left.
4. Each leaf is a part of exactly one front. Each front except the last is a part of exactly one later front. The last front leaves exactly the kept unknowns.
5. An unknown is a pivot only when all leaves that contain it lie in or below this front. Each unknown that is not kept is a pivot of exactly one front; a kept one never.
6. If `stage` is given, all pivots of one front have the same stage.
7. The result is a function of the arguments, without chance. The number of unknowns, the number of pivots and the parts of each front do not change if the unknowns are numbered in another way (with `kept` and `stage` changed accordingly).

A front without pivots (k = 0) occurs only as the last one: if several parts meet there and nothing is left to eliminate.

*The empty case.* If there is only one leaf and all its unknowns are kept, no front is formed, and the list is empty without a message. `check_elimination_order` stops on it (`assembly/index_checks.py:1669`: the leaf is in no front).

The options `small` and `lazy` and the shape of the tree decide only how large the fronts are.

**Computes.** For each unknown the number of leaves that contain it. A kept unknown gets 2⁴⁰ added, so that it is never complete. Then a walk through the tree, ends first. A *group* is a set of parts with its unknowns and, for each unknown, the number of leaves seen so far. Where groups meet they are joined. An unknown is *ready* if the number seen equals the number of all leaves that contain it. If enough is ready, a front is formed: it eliminates the ready unknowns, and one group is left with this front as its only part.

**Why.**
- *Joining.* A leaf begins in one group (:96, by :90 and :118 exactly once), and each group goes into exactly one later group (:103-107, :113, :117) or front. So the groups at any time contain different leaves, and the number seen for u is the number of leaves of this group that contain u. *(In one group each unknown stands once, so the sum at :69 counts right.)*
- *5.* "Ready" says that all leaves that contain u are in this group. So no other group contains u. After the front u is taken out of the group and never comes back. A kept unknown would need more than 2⁴⁰ leaves. Test :119 says that nothing but the kept unknowns is left at the end, so every other unknown was a pivot, once.
- *1 and 2.* Places are given in the order of elimination (:80-81), the kept ones last (:120). When a front is formed, none of its unknowns has a place yet, and all that are not its pivots get a later one. So after sorting (:122) the pivots are the first k. They are different, since `ids` has no repetition (:66).
- *3 and 4.* The unknowns of a front are the union over its groups (:66), and a group has the unknowns of its leaves and what its fronts have left (:83). After a front its number is the only part of the group (:83). The next front that contains this group is later. Without a ready unknown a front is formed only if `force` = 2 and several parts meet (:73). So k = 0 occurs only at the last call (:117), and there only for the last front: inside the loop :75-86 a further front is formed only if ready unknowns of a higher stage are left. At the end everything is in one group. If this group has several parts, or if something is ready, :73 lets a last front be formed (`force` = 2). If it has one part and nothing is ready, this part is a front that has taken in everything, so it is the last one that was formed.
- *6.* Line 78 keeps only the ready unknowns of the least stage; the loop goes on with the others in the next front. Each round takes at least one ready unknown away, so it ends.
- *7.* All decisions use numbers of elements, the keys, the order of the leaves in the list, the tree, the stages and the two options. The number of an unknown is used only to compare and to sort. ∎

**Used by.** `elimination/block.py:206`; `assembly/final_system.py:453, 546`; `assembly/index_checks.py:690`, which forms the plan again from the stored lists and tests it; `checks/side_conditions.py:522`, which uses 7. The properties are used by `elimination/block.py` (`part_of_fronts`, `free_pivot_counts`), `elimination/numeric.py` (`eliminate_fronts`: places at :194-195), `elimination/stored_forms.py` and `elimination/factor.py`.
*Tests of 1 to 5:* for the last system before the call that eliminates (`assembly/final_system.py:455, 548`), for the blocks at the end (`assembly/index_checks.py:691`).

**Open.** Nothing.

## Other functions

| function | lines | what it is |
|---|---|---|
| `harmonic_path` | 15-19 | part: the key of a leaf as a tuple; "C" becomes the empty one. Two different keys could give the same tuple only as x and (x); then :93 stops |
| `_postorder` | 22-32 | part: runs through the tree without nested calls, both halves before their node, the left one first |
| `symbolic_fronts.complete` | 63-86 | part: joins groups and forms fronts |
| `symbolic_fronts.of_cell` | 88-97 | part: the groups of one cell, one for each key |
| `symbolic_fronts.merge` | 99-107 | part: joins the groups of two halves. A group with key p goes to the shortest beginning of p that is present, so the result has all groups |
