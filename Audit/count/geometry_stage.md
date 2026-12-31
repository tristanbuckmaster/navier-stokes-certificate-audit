# count/geometry_stage.py

The stage `geometries`. A *geometry* is the set of ball matrices that turn the unknowns of a cell into its velocity, gradient, energies and rows of the equation (page of `cells/cell_geometry.py`).
For each shape of a cell and each angular mode k in a list, this file makes the geometry, hands it to the test `check_geometry` (`count/conformity_geometry.py`), stores the answer, and demands at the end that no test failed.
It rounds nothing itself. It supplies two properties to other pages: the tested arrays are those of the geometry, and the whole list was tested.
**The stage is evidence. No bound of the program rests on it.** What a passed test says, and what it does not say, stands on the page of `count/conformity_geometry.py`.
The proofs are by hand (29 December 2026). A second reader did them again from the source on the same day and added the assumptions on q. The program was not run and no data file was opened.

A *key* is (r₁, r₂, h, k, Q): the two radii, the height, the mode, the degree. A *unit* is one job of the stage.

## `geometry_of` (lines 45-65)

**Assumes.**
- The key satisfies what `geometry` assumes for the box (r₁, r₂, 0, h), the mode k and the degree Q: doubles with 0 ≤ r₁ < r₂ and h > 0; k a whole number, k = 0 if r₁ = 0; q ≥ 2 and Q ≥ q+2. *Caller: line 73, with the keys of `geometry_keys` (page of `count/conformity.py`). Test for the degrees and the axis: `cells/cell_geometry.py:299`.* The height h − 0 is exact.
- The contracts of `geometry` (page of `cells/cell_geometry.py`), `BallBackend.as_complex` (page of `arith/backends.py`) and `raise_if_fault` (page of `arith/residue_product.py`).
- All kernels run on one stream, the current one. *By reading: `count/` makes no stream (page of `arith/residue_product.py`, first assumption of `raise_if_fault`).*
- Copying an array from the card to the host changes no bit and waits for the work before it. *Specification: `Audit/Common/Assumptions.md`, section 3.*

**Concludes.** Three outputs: a table g, a table g2, and three numbers. The store of geometries is emptied. If the call returns:
1. g has the names S, V, Omega, E, E_omega, top, gram_S, gram_Om, gram_V, Gamma, phi, y0, yV, yZ; g2 has yy_S, yy_V, yy_Om. These are all names that `check_geometry` reads.
2. Each entry is a list (h, l, ρ) of arrays on the host, h and l complex, ρ real. It is, **bit for bit**, the ball matrix of the same name in the geometry for (r₁, r₂, 0, h), k, q, Q, made with xq = 0. A real matrix has got imaginary parts 0. So it encloses the same exact matrix, and every property of its words stays: ρ ≥ 0 or not finite, and |l| ≤ 2u|h| in each part where ρ and h are finite.
3. phi is the three blocks for the components r, θ, z, one below the other, in this order, and in the same way for h, l and ρ.
4. The numbers are (n_y, n_ξ, n_x) of this geometry.
5. No kernel that worked for these matrices reported a fault.

If a fault was reported, or a test in `geometry` failed, the call returns nothing. Nobody in this file catches the error; the unit is then not closed (`driver/worker.py:401-409`).

*Not claimed.* That radii are small or finite. That the balls are those of the leaves: the leaves with l ≠ 0 choose between the short and the long product by another limit, and they may use xq > 0 (page of `count/conformity_geometry.py`, `check_geometry`, second assumption).

**Computes.** Nothing: calls, copies, joining of arrays.

**Why.**
- *2.* xq has the value 0 if it is not given (`cells/cell_geometry.py:186`). For k ≥ 0 the matrices are the fields of the geometry; for k < 0 the fields of the conjugated one, which are formed when they are first asked for, here at :55-59 (page of `cells/cell_geometry.py`, `ConjugateGeometry.__init__`; its list has all the names above). `as_complex` keeps every word and adds imaginary parts 0. The three arrays are copied to the host one by one, and copied once more there, so that emptying the store at :63 does not touch them. "Encloses" gives ρ ≥ 0 or not finite, and |l| ≤ 2u|h| by (B1) on the page of `arith/kernels/balls.cuh`.
- *3.* The three blocks are joined along the rows, in the order of the list phi, separately for h, l and ρ. This is the order in which `CellGeometry._own_rows` joins them for Gamma (`cells/cell_geometry.py:798`).
- *5.* All matrices are formed and copied at :53-59. The word is read at :61, after that and before anything is returned. By conclusion 1 of `raise_if_fault` no bit was set. This also supplies the assumption "no fault is reported" of `geometry`. ∎

**Used by.** `run`, line 73; the arrays go to `check_geometry`, line 74.

**Open.** Nothing.

## `merge` (lines 88-98)

Exact. It includes `_every_mode` (26-32), `_keys` (35-37), `units` (40-42), `run` (68-76) and `_decoded` (79-85).

**Assumes.**
- `geometry_keys` gives a sorted list without repetition (*its section on the page of `count/conformity.py`*), from the cells, their degrees, m and the switch "all modes".
- The stored results of each unit were written by `run` and have not changed. *Test: the digest in `Store.get` (`Audit/driver/store.md`). That all units ran with the same program: `final.py:717, 738`.*
- `check_geometry` returns the key it was given and the list of the names that failed. *Its section on the page of `count/conformity_geometry.py`, Concludes.*
- A double is stored and read back exactly. *Contracts of `encode` and `as_double` (`Audit/driver/store.md`).*
- All units and this call read the same data files. *Later test, in the stage `final`: `final.py:300-304` with `:322-323`, called at `:818`, compares the checksums of the data files that each unit and each merge of the earlier stages read.* This is needed for q, which is not part of a key. For the keys see "Why", 1.
- The plan of the stage does not change during the call. *The driver writes it before it starts the units (`driver/run.py:165, 169`; these are the only calls of `put_plan`).*

**Concludes.** One output, the summary of the stage; nothing is changed. Let L be the list of `geometry_keys`, formed anew in this call. If the call returns:
1. *Complete.* The keys of the stored results are exactly the keys in L, each once. None is missing, none is there twice, none is foreign.
2. *Passed.* For each key in L, `check_geometry` was called with the arrays of `geometry_of` for this key and the q of the cells, and its list of failures was empty.
3. *Mode.* The entry `mode` is "all" if the option `geometries_sample` is missing in the plan or has a false value, or if there is no plan. Then L has, for each shape of a cell, all k = j·m with 0 ≤ j ≤ J, and one negative k if J > 0. Otherwise `mode` is "sample", and L has only j = 0, 1, J and the negative one.
4. The entry `passed` is true.

*Not covered:* the other negative k. The entries with the largest radius, the smallest quotient and the largest deviation are for the record; no line compares them with a limit.

*Who demands it.* `final.py:807` asks that the stage passed (`driver/stages.py:77`). `checks/clauses.py:925-927` asks for `mode` = "all". `checks/data_conditions.py:1510-1520` asks that there is at least one result and that its three numbers are finite.

**Computes.** Lists and comparisons. With n keys the units have the numbers i = 0, 40, 80, … < n, written in the name with at least three digits. Unit i tests the keys number i to i+39.

**Why.**
- *1.* Line 94 compares two sorted lists of tuples. They are equal exactly if every key occurs equally often in both. In L each key occurs once. The key is stored as four texts or whole numbers and comes back with the same values: a double as its hexadecimal text, k and Q as whole numbers. No entry is "not a number", since the boxes are tested doubles. So the comparison is one of exact numbers. If the data, or the option, had been different when a unit ran, so that its keys were others, the lists would differ and the call would stop. A change of q alone would not be seen here; see the assumption on the data files.
- *2.* `run` stores for each key what `check_geometry` returned (:73-75); the first entry is the key itself. `summarize_geometries` sets "ok" to true exactly if every list of failures is empty (page of `count/conformity.py`), and line 97 demands it. By 1 this covers all of L. A test that stopped with an error left no closed unit, so its results are missing, and reading them stops the call.
- *3.* The same function `_every_mode` gives the switch for L and the word at :96. The rest is the contract of `geometry_keys`.
- *An empty list* would pass lines 94 and 97. It does not occur: the driver refuses a stage without units (`driver/run.py:167-168`), and the clause named above asks for at least one result. ∎

**Used by.** The driver. Conclusion 1 is named on the pages of `count/conformity_geometry.py` and `checks/data_conditions.py`, conclusion 3 on the page of `checks/clauses.py`.

**Open.** Nothing.

## Other functions

| function | lines | class | remark |
|---|---|---|---|
| `_setup` | 21-23 | glue | the setup of block 0 (`leaf_setup_of`, `cells/leaf_setup.py`) |
| `_every_mode` | 26-32 | part of `merge` | false exactly if the plan has the option `geometries_sample` with a true value |
| `_keys` | 35-37 | part of `merge` | calls `geometry_keys` with the cells, degrees and m of the setup |
| `units` | 40-42 | part of `merge` | one name for every 40 keys; different numbers have different names |
| `geometry_of.host` | 54 | part of `geometry_of` | a small function inside; `functions.json` does not list it: one ball matrix as three arrays on the host, h and l complex, ρ real |
| `run` | 68-76 | part of `merge` | makes and tests the geometries of one unit and stores the answers. A failed test does not stop it; `merge` does |
| `_decoded` | 79-85 | part of `merge` | turns hexadecimal texts, "inf", "-inf" and "nan" back into doubles, also inside lists |
