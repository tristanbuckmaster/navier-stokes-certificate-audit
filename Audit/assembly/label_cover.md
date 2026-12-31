# assembly/label_cover.py

The modes of the field have labels (n, l), all pairs of whole numbers. On each cell of the mesh only finitely many of them are in the matrices. For all others a pointwise inequality is needed, on the cell and outside the mesh. `exterior/labels.py` and `weights/tail.py` test this inequality for rectangles of labels and write the rectangles down as *entries*.
This file tests that no label is forgotten: for each cell, and for the region outside the mesh, each label is in the matrices, or in the *band*, or in an entry.
Only whole numbers and fractions occur. Nothing is rounded. The words for suppliers are those of `Audit/Common/Words.md`, section 4.
The only caller is `assembly/index_checks.py:1603`, which demands that the list of gaps is empty (:1605).

## Notation (used by all sections)

- *Cell* K: a square in (r, z), with whole numbers J_K ≥ 0 and l_K ≥ 0 and a finite set W_K of pairs (a, b), the harmonics that couple the modes on K. W_K contains (0, 0).
- *Region:* a cell, or the outside of the mesh, called "ext".
- Because the field is real, (n, l) and (−n, −l) are the same mode. So only l ≥ 0 is looked at, and for l = 0 one of n, −n is enough.
- *Resolved on K:* |n| ≤ J_K and 0 ≤ l ≤ l_K.
- *Band of K:* all labels (n₁ + a, l₁ + b) with |n₁| ≤ J_K, |l₁| ≤ l_K, (a, b) ∈ W_K, as far as 0 ≤ l₁ + b ≤ l_K. Those with |n₁ + a| ≤ J_K are resolved. For the others the pointwise inequality is tested in the leaves (`cells/leaf_data.py:270-276`), for the label or for its negative: the leaf of the block |l₁| treats (n₁ + a, l₁ + b) if l₁ ≥ 0, and (−n₁ − a, −l₁ − b) if l₁ < 0. That the leaves took exactly these labels: *test `assembly/index_checks.py:1056-1064`*, with the set formed at `assembly/index_checks.py:165-180`; W_K = −W_K by *test `assembly/index_checks.py:1602`*.
- *Entry of a region:* (n₋, n₊, l₋, l₊, name, constant). It means all labels with n₋ ≤ n ≤ n₊ and l₋ ≤ l ≤ l₊. A missing n₋ is −∞, a missing n₊ or l₊ is +∞. l₋ must be given. The name is "pt" (the inequality holds at each point of the region) or "ext" (an integral inequality with a constant H outside a square).
- B = 10⁶ (`UNBOUNDED`).

## `_well_formed` (lines 30-49)

Exact. It returns true exactly if all of this holds: every region that is named is a cell of the list or "ext"; l₋ is given; every given bound is a whole number of modulus < B; n₋ ≤ n₊ and 0 ≤ l₋ ≤ l₊ after −B and B were put for the other missing bounds; "pt" has no constant and "ext" has one; "ext" stands only in the region "ext", only with n₋ = n₊ = 0 and H = 2. A bound that is a floating number or a truth value gives false. An entry with fewer than six members stops `uncovered` with an error (:83); members after the sixth are not looked at. *Assumption:* none on the entries. *Caller:* `uncovered` (:85), which reports a gap called "format" if the answer is false.
So "ext" entries never stand in a cell, and the missing bounds −B, B cannot be confused with given ones.

## `_cuts` (lines 52-56)

Exact. For a list of whole numbers and first ≤ last it returns, sorted and each once, all of first, …, last and those v of the list for which |v| < B and |v−1| < B. *Callers:* :89 and :91, for the beginnings of the classes in `uncovered`. A value that is left out only makes a class larger. Then an entry may fail to contain a whole class and is not counted. This can give a false gap, never hide one.

## `_exterior_shape` (lines 59-74)

**Assumes.**
- `corners` has one row (r₀, r₁, z₀, z₁) of whole numbers for each cell, r₀ < r₁, 0 ≤ z₀ < z₁, and the cells have disjoint interiors. *Caller: `uncovered` (:137); cells: `SkeletonBooking.check_triples`, `SkeletonBooking.check_cover` on the page of `assembly/skeleton.py`, with the comparison of the boxes at `assembly/index_checks.py:239-241`.*
- `outside` marks the cells that are looked at. *Caller :149.*
- Sums of heights fit into 64 bits. *The sum of the heights in one strip of disjoint cells is at most the largest z₁. In units of the smallest cell it is at most 2^Λ, Λ the finest level. The same coordinates in finer or equal units were written into arrays of 64-bit integers at `assembly/skeleton_data.py:57, 68`; Python stops there if a number does not fit.*

**Concludes.** Two truth values, `staircase` and `square`; nothing is changed. Let U be the union of the marked cells.
- `staircase` true: U = {0 ≤ r, 0 ≤ z ≤ h(r)} between the first and the last r-coordinate of all cells, where h is a step function that does not increase and is > 0 on the first strip.
- `square` true: in addition h takes only one value X besides 0, and the marked cells reach exactly to r = X. If the first r-coordinate is 0, then U = [0, X]².

That the first coordinate is 0 is not tested. *It is so: the cells fill the root square (`check_cover`).*
If no cell is marked, `staircase` is false.

**Computes.** For each strip between neighbouring r-coordinates: the marked cells that cross it, their largest z₁, and the sum of their heights. The sum must be equal to the largest z₁.

**Why.** Disjoint intervals in [0, top] whose lengths add up to top fill [0, top]. The rest is by reading. ∎

**Used by.** `uncovered` (:149).

**Open.** Nothing.

## `uncovered` (lines 77-162)

**Assumes.**
- `cells` gives for each cell the box and J_K ≥ 0. *Caller: `assembly/index_checks.py:1603`; J_K ≥ 0: test `assembly/skeleton.py:190` on the J of the tables, which is the same J by `assembly/index_checks.py:236`, for all cells, since all are active in block 0.*
- `harmonics` gives W_K for each cell, not empty. *Caller: `assembly/index_checks.py:1601`, which adds (0, 0).* That it is the set which the matrices use: *data check `assembly/index_checks.py:273-289, 905-919`.*
- `l_max` gives l_K ≥ 0 for each cell. *Caller: `assembly/index_checks.py:84-85`, formed at :35-49.*
- `labels` gives the entries. *Tests: `_well_formed`.* That each entry is true, that is, that the inequality was tested for all its labels on the whole region: *caller `exterior/labels.py`, section `exterior_labels`, conclusions 1 and 2, and `weights/tail.py`, section `tail_tests`; both reports must say "passed": `assembly/index_checks.py:1593`.* Names of cells are translated at `assembly/index_layout.py:192-201`, and no list is changed or lost there: *section `label_summary` on the page of that file*. An unknown name is refused at line 33 of this file.
- The boxes are whole multiples of the smallest cell width. *Data check: `assembly/index_checks.py:239-241`: each box is a dyadic square of a common grid.* This is needed only for the shape; line 137 cuts off fractions.
- m is a whole number. It is used only in a branch that no entry reaches, see below.

**Concludes.** One output, a list of gaps; no argument is changed. **If the list is empty:**
1. *Cells.* For each cell K and all whole numbers n and l ≥ 0, the label (n, l) is resolved on K, or in the band of K, or in an entry "pt" of K. For l = 0 this holds for (n, 0) or for (−n, 0).
2. *Outside.* For all n and l ≥ 0, the label (n, l) is in an entry "pt" of the region "ext", or n = 0 and it is in an entry "ext" with H = 2. For l = 0, n ≠ 0, one of (n, 0), (−n, 0) is in an entry "pt".
3. If some label is not in a "pt" entry outside, the union of all cells is a square [0, X]². This is what the entry "ext" with H = 2 needs.

If the list is not empty, it names a few gaps. Then the caller fails, and the run stops at `count/assembly.py:144`. An error has the same effect. Nothing of a failed call is used.
**What it does not say.** A label may be covered twice, for instance be resolved and in an entry; this is harmless. The truth of the entries is not tested here.

*Branches.* A label outside that lies in no entry at all gives a gap (:144-146). The tests with k = m·|n| ≠ 0 (:157) cannot be reached without a gap, because "ext" exists only for n = 0. The set of cells that carry "ext" is always empty, so :144 asks only about the region outside, and `_exterior_shape` looks at all cells.

**Computes.**
- Let N = max_K (J_K + max |a|) + 1 and M = max_K l_K + 1. The whole numbers n are cut into classes of neighbours: single numbers for −N ≤ n ≤ N (*test :101-102*), larger ones beyond, cut at the bounds of all entries. The first class begins at −B and stands for everything down to −∞, the last ends at B and stands for everything up to +∞. The same for l ≥ 0, single numbers for 0 ≤ l ≤ M.
- For each region a table with one truth value for each pair of classes. An entry counts for a pair only if the whole pair lies in it. Resolved labels: |n| ≤ J_K, l ≤ l_K. Band for (a, b): |n − a| ≤ J_K and max(0, b − l_K) ≤ l ≤ min(l_K, l_K + b).
- The row l = 0 is united with its mirror image n → −n, if the classes are symmetric; else it is left as it is, which is stricter.
- Every value must be true. For the pairs that are not covered by "pt" everywhere, the region "ext" must have the entry "ext", H must be 2, and the shape a square.

**Why.** A class that begins at −B lies in an entry only if the entry has no lower bound, since given bounds have modulus < B (`_well_formed`). Then the entry contains all numbers of the class down to −∞. The same at +B. So a pair that counts as covered is covered in ℤ². Resolved and band labels have |n| ≤ N − 1 and l ≤ M − 1, where the classes are single numbers, so the places in the table are the right ones. Every (n, l) with l ≥ 0 lies in one pair. ∎

**Used by.** `assembly/index_checks.py:1603-1605`. On it rests that the finitely many matrices and the pointwise tests together cover all modes.

**Open.** Nothing.

## Other functions

| function | lines | class | remark |
|---|---|---|---|
| `_rectangle` | 21-27 | part | the four bounds of an entry, with −B and B for missing ones; in `uncovered` |
| `uncovered.inside` | 94-97 | part | the table of the pairs of classes that lie wholly in an entry; in `uncovered` |
