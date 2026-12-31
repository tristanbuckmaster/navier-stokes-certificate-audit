# count/global_stage.py

The stage `global_leaf`. It calls `make_global_leaf` (`cells/global_leaf.py`) once, for the matrix that joins the columns κ and ζ of block 0, and stores the result.
It forms no number itself.
Results: `global_leaf` (matrix H, second matrix L, names of the columns) and `global_charges` (for each cell bounds of the charges of the modes that are not resolved, as arrays; `cells/global_leaf.py:89-100`). They are read by `assembly/final_system.py:620-623`, `count/count.py:316-319, 339`, `exterior/stage.py:29`, `checks/clauses.py:506`.
Read a second time on 29 December 2026: every section against the source, the suppliers at their lines. The contract of `make_global_leaf` was read, not proved again. No program was run and no data file was opened.

## `arrays_digest` (lines 11-16)

Exact. The SHA-256 of the bytes of all arrays, one after the other, in the order of their names. *Assumes* a table of number arrays. Equal digests mean that the joined bytes are equal (up to a collision of SHA-256). Names, shapes, types and the places where one array ends and the next begins are not in the digest: two tables that differ only there have the same digest. *Harmless in its use: both sides are the same stored file, read by the same names.* The function `exterior/stage.py:13-16` gives the same value for the same arrays. **Used by.** `count/count.py:339-340`, which compares with the digests that `exterior/stage.py:36` noted. **Open.** Nothing.

## `global_columns` (lines 23-25)

Exact. From the index of block 0 it takes the numbers of the unknowns of the two groups "kappa" and "zeta", unchanged. If one is missing, `make_global_leaf` stops (`cells/global_leaf.py:71-72`). **Used by.** Line 33. **Open.** Nothing.

## `run` (lines 28-43)

**Assumes.**
- `make_global_leaf` keeps its contract (`Audit/cells/global_leaf.md`). In particular the names in its list `keys` stand in the order of the rows of H and L.
- The index of block 0 is the stored one. *Contract of `index_of_block` (`count/tree_stage.py:70-84`, `Audit/count/tree_stage.md`). It is read from the units of the leaves; `count/count.py:183` compares `ids` with the index that the tree of block 0 stored.*

**Concludes.** No return value. If the call ends:
1. H and L have 2k rows and 2k columns (:34). The rows are κ₀, …, κ_(k−1), ζ₀, …, ζ_(k−1); this is conclusion 2 of `make_global_leaf`, the test sees only the size.
2. The arrays H, L and `ids` are stored bit for bit (`Store.put`, `Audit/driver/store.md`).
3. The arrays `kinds` and `numbers` and the list `keys` in the summary are **made from the same list**, in the same order (:35-38). So the row i of H belongs to the pair (`kinds`[i], `numbers`[i]) and to `keys`[i].
4. The constants `par` and `terms` are stored exactly; a double as hexadecimal text, a fraction as text, a tuple as list (`encode`, `Audit/driver/store.md`).
5. If there are charges (`make_global_leaf` always returns them, `cells/global_leaf.py:89`), all their arrays are stored bit for bit under `global_charges`, except `lb`. This one is tested to be a single whole number (:41) and stored as such.

**Computes.** Nothing.

**Why.** Read off from the lines.

**Used by.** `assembly/final_system.py:620-623` (2, 3); `count/count.py:183, 316-319` (2, 3, 4); `exterior/stage.py:29-30` and `checks/clauses.py:506` (5).

**Open.** Nothing.

## Other functions

| function | lines | what it is |
|---|---|---|
| `units` | 19-20 | glue: one unit |
| `merge` | 46-48 | glue: hands on the stored summary with "passed" true |
