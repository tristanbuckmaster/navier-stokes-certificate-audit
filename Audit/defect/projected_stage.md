# defect/projected_stage.py

F₀ is the error of the equation for the stored state, taken at the centre of the box of parameters and without forcing fields. On each cell K of a mesh of rectangles only the part of F₀ counts that acts on test fields without divergence. The file `defect/projected.py` bounds a weighted norm of this part. The present file runs that computation in 8 parts: it reads and tests the cells and their weights, stores each part, joins the parts, and writes the result as exact fractions. Its results go to `final.py:102-104` and `checks/side_conditions.py:611`; `checks/data_conditions.py:703` reads the stored parts.

**Notation.** ":42" means line 42 of this file. u = 2⁻⁵³, RN is rounding to the nearest double. K = [ρ₀,ρ₁]×[z₀,z₁] is a cell in cylinder coordinates, n_max(K) its largest azimuthal number, f_K its weight factor (`taufac` in the data), q the degree of its polynomials. τ^π_l, l = 0, …, l_max, are the row weights of this stage; they are exact fractions among the parameters (`data/read.py:1145`). T_l = RN(τ^π_l) is the table of doubles made from them (`data/read.py:847`). T_l can lie below τ^π_l by a relative u. *Where this is paid:* for `x_pi` in this file, by the factor at :117; for `tau` in `final.py:538`. See `_merge`, conclusions 1 and 3 and the table there. P_{K,(n,l)} and mult are defined on the page `defect/projected.md`, section `projected_bound`. The norm S(F₀), called T(F₀) there, is given by: S(F₀)² is the sum of 4π·T_|l|·f_K·mult·‖P_{K,(n,l)}F₀‖² over all K and all labels (n, l) of the list there (one of each pair of conjugate labels) with n ≤ n_max(K) and |l| ≤ l_max. S^π(F₀) is the same with τ^π_|l| instead of T_|l|.

A failed test gives no result. No function on the way catches it: `driver/worker.py:401-409` records a failed `require` and ends the process, and any other error (for example `defect/projected.py:823`) ends it, too. There is no range monitor in this stage (`driver/stages.py:72`).

## `_cells` (lines 25-45)

**Assumes.**
- `certificate_cells` gives for each cell K of the data, each exactly once, the numbers ρ₀, ρ₁, z₀, z₁, n_max(K), f_K, and besides q and the list T_0, T_1, …, in this order. *Contract of the called function, page `data/read.md`, `Data.certificate_cells`, conclusions 1 to 4 (`data/read.py:838-847`). That no cell is named twice is tested at `data/read.py:831`. That the box numbers, n_max and f_K lose nothing when they become doubles or whole numbers is tested at `data/read.py:841-843`; "not a number" fails there.* The T_l may differ from τ^π_l; the section `_merge` pays for this.
- NumPy compares doubles exactly, and its minimum and maximum of two finite doubles are exact. *Specification: IEEE 754.*

Nothing is assumed about signs, order or size.

**Concludes.** Three outputs: a dictionary `cells` (box, n_max, weight, q, l_max, table), the table T_0, T_1, …, and the factors f_K. Nothing is changed. If the function returns:
1. There is at least one cell. All box numbers are finite, 0 ≤ ρ₀ < ρ₁ and 0 ≤ z₀ < z₁ (*tests :33-35*). The interiors of two different cells are disjoint (*test :40-42*).
2. n_max(K) is a whole number ≥ 0. f_K is finite and > 0 (*tests :36-37*).
3. All T_l are finite and ≥ 0, and there is at least one. q is a whole number ≥ 2 (*tests :38-39*). l_max + 1 is the length of the table, and `table` as a function gives T_l for 0 ≤ l ≤ l_max.
4. The weights in the dictionary are not f_K but raised numbers w_K = RN(f_K·(1+2⁻²²)). Always w_K ≥ f_K. If 2⁻¹⁰²² ≤ f_K ≤ 1, then w_K is finite and w_K ≥ (1−u)(1+2⁻²²)·f_K. *This range is a data check: the lower end `checks/data_conditions.py:1617`, demanded at `checks/side_conditions.py:690, 738`; the upper end `count/count.py:143`, demanded at `count/count.py:235` and `final.py:215`. That w_K itself is finite and ≥ 2⁻¹⁰²² is tested once more at `checks/data_conditions.py:1616-1620`.*
5. The second and third output are T_l and f_K without this factor.

"Not a number" and ±∞ fail the tests :34, :37 and :38, which come before every use of the numbers. An empty list of cells fails :33.

*Not tested here:* T_l > 0 (`checks/data_conditions.py:1610`); q ≤ 10, box numbers ≤ 6·10⁴ and half sides ≥ 0.625 (`defect/projected.py:416, 422, 423`). The function `table` does not test its argument; for a negative l it would return a number from the end of the list without an error. *All callers give |l| ≤ l_max: `defect/projected.py:614` with `defect/projected.py:595-596`, and `defect/projected.py:873`, where |l| ≤ min(12, l_max) by :74.*

**Computes.** Exact comparisons, and one rounded product for each cell, w_K. The factor 1+2⁻²² is a double. For the overlap: for each ordered pair (K, K′), also K = K′, whether max(ρ₀,ρ₀′) < min(ρ₁,ρ₁′) and max(z₀,z₀′) < min(z₁,z₁′). The number of true pairs must be the number of cells.

**Why.** Two open rectangles meet exactly if both pairs of open intervals meet. Each cell meets itself, because ρ₀ < ρ₁ and z₀ < z₁. So the number of true pairs is the number of cells exactly if no two different cells meet. For 4: f_K is a double and f_K·(1+2⁻²²) ≥ f_K, and rounding keeps the order. At f_K ≥ 2⁻¹⁰²² one rounding costs at most the factor 1−u. ∎

**In Lean** (`Audit/defect/projected_stage.lean`). `_cells.contract`, the rounded step of conclusion 4 for one cell with a finite f_K > 0: w_K = RN(f_K·(1+2⁻²²)), w_K ≥ f_K, and for 2⁻¹⁰²² ≤ f_K ≤ 1 it is finite and ≥ (1−u)(1+2⁻²²)·f_K. An example meets the assumptions. *Left out:* the tests :33-42 and conclusions 1 to 3 and 5.

**Used by.** `_run` (:70), which uses the dictionary, and `_merge` (:105), which uses all three. The dictionary goes on to `projected_defect` (:74) and `projected_bound` (:108). The factor 1+2⁻²² pays there for the rounding of the long sum over all cells and labels (`defect/projected.py:876`).

**Open.** Nothing.

## `_run` (lines 67-79)

It rounds nothing. But the page of `defect/projected.py` names it as supplier, so it has a contract.

**Assumes.**
- `unit` is one of the names part_0, …, part_7. *Caller: `run` (:64), called by `driver/worker.py:376` with a name of the list that `units` (:53-54) makes. A part stored under another name would never be read, see :106.*
- Contracts of `_cells` and of `projected_defect` (`defect/projected.py:452-678`).
- `_state` gives the stored state, with its pressure. *Contracts of the called functions: page `data/read.md`, `half_domain` (`data/read.py:343-355`): the field exactly, the pressure included; page `orbit/families.md`, `field_on_card` (`orbit/families.py:119-128`).*
- The parameter λ̄⁰, the factors of the forcing fields at the centre, is a list of exact fractions, one for each of the k ≥ 1 forcing fields. *Test `data/read.py:769, 774-776`.*

**Concludes.** No returned value. The output is the file `moments` of this part in the store. Besides, line :68 starts eight helper processes, if there are none yet, and `projected_defect` fills its two memories; neither changes a number. If the function ends:
1. λ̄⁰ = 0, exactly (*test :71*). So F₀ contains no forcing field, and the computation, which gets none, is complete. `final.py:263` tests it again.
2. The state has the form 'rot' or 'conv' (*test :73*). The reader always writes 'rot' (`data/read.py:354`; page `data/read.md`, `half_domain`), so the option `rot` of `projected_defect` is always true.
3. `projected_defect` was called with the tested cells of `_cells`, with l_proj = min(12, l_max), degrees of the fit ≤ 52, 64 bits for the matrix products in whole numbers, 4·10⁹ bytes as the size of a batch, and the part (p, 8), where p is the number in the name.
4. The file holds everything that `projected_defect` returned, without change, and the five options of :59. So the conclusions of `projected_defect` hold for the stored numbers.

If a test fails, nothing is stored by :76, and the part is not closed (`driver/worker.py:386`).

Line :69 tests that no switch for shorter numbers is set, and tries two matrix products on the card: one with whole entries, and one with the entry 2⁻²⁰⁰ (`orbit/box.py:34-56`). This is evidence that these products are made with doubles and that small numbers are kept. No conclusion of this file rests on it.

**Computes.** Nothing with rounding.

**Why.** Read off from the tests. The tests come before the store.

**Used by.** `run` (:64). `_merge` reads the stored parts through `_load`; `checks/data_conditions.py:700-703` reads their `conditions`.

**Open.** Nothing.

## `_load` (lines 82-90)

Exact. It reads one stored part back. The result has the same numbers and the same kinds of keys as the dictionary that `projected_defect` returned for this part: seven arrays, the tested numbers in `conditions` and `underflow`, m, the list of labels, the two lists of polar cells, and the pairs of fractions in `acc`. In addition it has the options of the part and the checksums of the data files that the part has read.
Assumed: the files are those that `_run` wrote. *Test: the checksums at `driver/store.py:178-192`, for each file that is read.* Doubles come back unchanged, as text in hexadecimal form (`driver/store.py:38-39`) or in NumPy's format; fractions are stored as text p/q and are exact. *Specification: `Audit/Common/Assumptions.md`, section 6.* The checksums of the data files are written by `driver/worker.py:381`, at the end of the part.
Labels and polar cells are turned into tuples again. `projected_bound` needs this, because it compares lists of tuples (`defect/projected.py:822`). Used by `_merge` (:106). Open: nothing.

## `require_same_inputs` (lines 93-96)

Exact; it returns nothing and changes nothing. If it returns, then
- all parts used the same five settings, those of :18-22 (8 parts, l_proj 12, degree 52, 64 bits, 4·10⁹ bytes). So the numbers p of the parts all refer to the same division into 8;
- all parts have read the same data files with the same SHA-256 checksums. So F₀, the cells and the weights are the same in all parts.

Assumed: `parts` is not empty (*caller :106, 8 parts*), and each entry comes from `_load`. The checksum is taken at the end of the part, not when the file is read. A file that was changed before that moment and stayed changed is found later: `final.py:338-343` compares every recorded checksum with the list that the stage `data_hash` tested at the start of the run (`driver/data_hash.py:119-134`). Only a file that was changed, read, and changed back before the checksum was taken would escape. That nobody does this is a standing assumption about the run (`Audit/Common/Assumptions.md`, section 8, N9); no line tests it. The function does not say that the merge itself reads the same files; that is tested at `final.py:322-323`. That all parts ran the same program is tested at `driver/store.py:124-126`. Used by `_merge` (:107). Open: nothing.

## `_merge` (lines 104-121)

**Assumes.**
- The 8 parts are the results of `projected_defect` for (p, 8), p = 0, …, 7, each with its conclusions. *Caller of `projected_defect`: `_run`, conclusions 3 and 4, and `_load`; the names come from `units` (:54).* Same options and same data in all parts. *Test :107.*
- The cells and weights read at :105 are those of the parts. *Test `final.py:322-323`: the checksums of the data files are equal in all parts and in the merge (written at `driver/worker.py:381, 396`).* They also stand in the same order, so that row K of the stored arrays belongs to cell K here. *Contract of `certificate_cells`: sorted by the name of the cell, `data/read.py:840`.*
- Contracts of `_cells`, `projected_bound` and `require_few_nodes`. The second one gives, with X = its result `xN`: S(F₀) ≤ X + a₀. Here a₀ = λ(X) ≥ 0 is the loss of very small numbers (`Audit/Common/Words.md`, section 3). Let τ\* be the largest product T_l·f_K. That page derives (Why, *Loss*) a₀ ≤ 10⁻⁶²·√max(1, τ\*) if (M) the last break before 1 in the state's mesh in t is ≥ 1/2, and a₀ ≤ 10⁻¹²⁰·√max(1, τ\*) under a second condition (M′) on the mesh. *No line tests an upper limit for τ\* or the condition (M). Both hold on this data, see Open.*
- T_l ≥ (1−u)·τ^π_l. *Contract of `Data.certificate_cells`, conclusion 3 (`data/read.py:847`): T_l is the nearest double. T_l ≥ 2⁻¹⁰²² is a data check, `checks/data_conditions.py:1610`, demanded at `checks/side_conditions.py:690, 738`.*
- NumPy's `hypot` of two doubles has a relative error of at most 9000u ≈ 10⁻¹². *Specification: `Audit/Common/Assumptions.md`, section 8, L7 (≤ 3u); source of NumPy 2.5.5 and manual of the GNU C library.*
- ρ₁ and z₁ are ≤ 6·10⁴, and ρ₁ > 1. So `hypot` has nothing very large or very small. *Test `defect/projected.py:422-423`, called at `defect/projected.py:558`, in each part and for all cells.*
- Python writes a double with 18 digits with an error of at most one unit of the last digit, and `repr` writes a decimal number that rounds back to the same double. *Specification: `Audit/Common/Assumptions.md`, section 8, N7, and section 6.* For the 18 digits an error of 50 units would do no harm.

**Concludes.** One output, a dictionary with nine entries. No argument and no stored file is changed.
1. **`x_pi`**, an exact fraction, with **S^π(F₀) ≤ x_pi + 1.1·a₀ + 10⁻³²⁰**. More exactly x_pi ≥ (1+8u)·X if X ≥ 2⁻¹⁰²². `final.py:573` adds 10⁻²⁰, which has to pay for the last two terms.
2. **`R_rows`**, an exact fraction: every point of every cell K has distance ≤ `R_rows` from 0.
3. **`tau`** = (max_l T_l)·(max_K f_K), exactly. So `tau` ≥ (1−u)·(max_l τ^π_l)·(max_K f_K). The raised weights w_K are not in it, and nobody needs them there.
4. **`tl`**, the list of the decimal texts of T_0, T_1, …, as exact fractions. Each differs from T_l by at most a relative u, up or down. `final.py:259` asks that the list is equal to τ^π_0, τ^π_1, …. A pass means that this stage used the table of the parameters.
5. `lambda_bar_0`: the parameter λ̄⁰, exactly. It is not tested here, but in each part (:71) and at `final.py:263`.
6. `terms`, `allowance_conditions`, `underflow_conditions`: the other numbers of `projected_bound`, and for each tested number of the parts the largest one (the smallest one for `h_min` and `numbers_min`), and `nodes_per_cell_max`, the largest number of nodes on a cell in all parts together. They are only recorded. The clause that tests the stored limits again reads the parts, not this summary (`checks/data_conditions.py:700-703`).
7. `passed` = true. It says only that the merge came to its end (`final.py:158`).

If the function returns, then also: X is finite and ≥ 0 (*test :115; "not a number" and ±∞ fail*), and each cell has at most 10⁹ nodes in all parts together (*test :111*). If X·(1+10⁻¹⁵) or the root for `R_rows` were not finite, the text would be no fraction, and Python stops with an error.

**Computes.** *Exact objects:* S^π(F₀); max_K |(ρ₁, z₁)|; (max τ^π_l)(max f_K). *Steps:*
- X = `xN` of `projected_bound`. F = RN(1+10⁻¹⁵) = 1+10u. `x_pi` = RN(X·F), written with 18 digits.
- h = the largest computed root of ρ₁²+z₁². F′ = RN(1+10⁻¹²) = 1+9008u. `R_rows` = RN(h·F′), as decimal text by `repr`.
- `tau` and `tl` as above, in exact fractions.
- The numbers of nodes of the 8 parts are added. They are whole numbers far below 2⁵³, so the sums are exact.

| allowance | pays for | needed | there |
|---|---|---|---|
| F, :117 | one product, 18 digits, T_l instead of τ^π_l | 1.7u | 10u |
| F′, :118 | `hypot`, one product, the decimal text | 2u + the error of `hypot` | 9008u |
| none, :119 | T_l instead of τ^π_l, paid in `final.py:538` | 1.01u | 2⁻¹⁹ |

**Why.**
1. Let X ≥ 2⁻¹⁰²². The product is ≥ (1−u)(1+10u)X, and the text changes it by at most a relative 10⁻¹⁷ < 0.1u. So x_pi ≥ (1+8.8u)X. Each term of S^π(F₀)² is at most 1/(1−u) times the term of S(F₀)². Hence S^π(F₀) ≤ (1+0.51u)(X+a₀) ≤ x_pi + 1.1a₀. If X < 2⁻¹⁰²², then RN(X·F) ≥ X, since F ≥ 1 and rounding keeps the order. The text and the factor 1+0.51u then cost less than 10⁻³²².
2. The point of K farthest from 0 is (ρ₁, z₁), because ρ₀, z₀ ≥ 0. And (1−9000u)(1+9008u)(1−u)² > 1.
3. Rounding keeps the order, so max T_l = RN(max τ^π_l) ≥ (1−u)·max τ^π_l. ∎

**In Lean** (`Audit/defect/projected_stage.lean`). `_merge.contract`: conclusions 1 to 4 and the tests :111 and :115, for every result. An example has a result, and another meets the assumptions. *Assumed, as hypotheses:* 1 ≤ ρ₁ ≤ 6·10⁴, |z₁| ≤ 6·10⁴, f_K > 0; τ^π_l ≥ 0; T_l finite, at least 2⁻¹⁰²² and at least (1−u)·τ^π_l; `hypot` within 9000u; the two forms of a decimal text. For the bound of S^π(F₀) in conclusion 1, S(F₀) ≤ X + a₀ is also a hypothesis: it is the contract of `projected_bound`. *Left out:* the loading of the 8 parts, `require_same_inputs`, and conclusions 5 to 7.

**Used by.** `merge` (:101). Its caller is `driver/worker.py:393`, which stores the dictionary as the summary of the stage. Readers:
- `final.py:573, 581`: x_pi in the bound N′. Let τ_l be the row weights of the count and k_x² = max_l τ_l/τ^π_l (`final.py:578`). Then the norm with the weights τ_l·f_K is at most k_x·S^π(F₀). This is why conclusion 1 speaks of τ^π_l and not of T_l.
- `final.py:579-580`: from `tau`·max τ_l/max τ^π_l ≤ τ(1+2⁻¹⁹) and conclusion 3 follows (max τ_l)(max f_K) ≤ τ(1+2⁻¹⁸), the size that `final.py:538` uses.
- `checks/clauses.py:199, 352` and `checks/side_conditions.py:326` call the same function of `final.py` again, with the same numbers.
- `final.py:259, 262, 263` and `checks/side_conditions.py:611-612`: `tl`, `R_rows` (against R_m and R_Π), λ̄⁰.

*The rows of the count lie in the spaces of the projections* (used at `final.py:573, 581`; page `final.md`, (e3)). This is algebra; nothing is rounded.
- *Claim.* Let ι = (n, l) be a resolved label of a cell K, ψ_c its test fields, Γ their Gram matrix on K, and f_c = ∫_K ψ̄_c·H for a field H of this label in L²(K). Then f\*Γ⁻¹f ≤ ‖P_{K,(n,l)}H‖². (In Lean, for a closed subspace of a complex Hilbert space that holds the ψ_c, and an invertible Γ: `Common.GramProjection.gram_le_projection`, `Audit/Common/GramProjection.lean`. That the columns of `_tests` lie in the space of the fields is `TestSpace.column_mem` (`Audit/Common/TestFieldsInProjectionSpace.lean`); the map into L² of the cell is not built.)
- *Why.* f\*Γ⁻¹f is the square of the norm of the projection of H on the span of the ψ_c. This span lies in the space of P_{K,(n,l)}: each ψ_c has divergence 0 with the factor e^{ikφ}, k = n·m, and its components along r, θ, z are polynomials of degrees (q, q−1), (q, q), (q−1, q) in (r, z) (page `cells/cell_geometry.md`, `CellGeometry._tests`, conclusion 1). These are the degrees in the definition of P (page `defect/projected.md`, `projected_bound`, Notation). A shift of z changes neither. *In Lean (`Common/TestFieldsInProjectionSpace.lean`): `TestSpace.column_mem` (each column of `_tests` lies in this space) and `TestSpace.rows_below_projection` (the inequality, for any linear map of the space into a Hilbert space). The map into L² of the cell is not built there.*
- *Same numbers on both sides.* The box, J, `taufac` and q come from the same list of cells: here through `certificate_cells` (`data/read.py:838-847`), in the leaves through `cells` (`cells/leaf_setup.py:172, 382`; `cells/leaf_data.py:75-77`). The resolved labels have |n| ≤ J and |l| ≤ top (page `Common/CellForm.md`, section 1), and top ≤ l_\* (`cells/leaf_setup.py:192-194`). Here l_max = l_\*: tests `final.py:216, 259`. So each row has a label that is summed here. The weight of the row is at most f_K·τ_l (page `count/count.md`, `tau_rows_in_envelope`).
- *Not said here:* that the rows of the coercive estimate are these f, with the factor 1/c. That is mathematics of the main theorem.

**Open.**
- **[warning]** Carried over from `projected_bound`: no line gives an upper limit for the products T_l·f_K, and no line tests the condition (M) on the state's mesh. So a₀ is not shown to be below 10⁻²⁰. The factors f_K are at most 1 (`count/count.py:143`), but the numbers τ^π_l have no limit, and a common factor of all τ^π_l cancels in `final.py:578-580`. By the estimate on the page of `projected_bound`, products up to 10⁸⁰ do no harm under (M), and up to 10¹⁸⁰ under (M′). *This data keeps it* (`LIMITS.md`, row 28). This function returns the largest product as `tau`, exactly. In the certified run it is 7036877936203609/17592186044416 ≈ 400.0002 (`LIMITS.md`, section 0). By conclusion 3 this number depends on the data files only, not on the card or the libraries, so every run with these files has it. Then a₀ < 3·10⁻⁶¹ under (M) and a₀ < 3·10⁻¹¹⁹ under (M′), both far below 10⁻²⁰. (M) and (M′) hold for the state file of this data (`LIMITS.md`, row 34; page `defect/projected.md`, `projected_bound`, Open). A copy of the data agrees: the largest T_l is 400.0002, the largest f_K is 1 (page `checks/data_conditions.md`, `finite_tau_faults`). The program itself does not test the size. It records one more hint: `equal_to_tau_rows` (`checks/data_conditions.py:1642-1647`) says whether the doubles T_l equal those of the row weights τ_l of the count. If it is true, all products are at most about 400 by `final.py:212`, `checks/clauses.py:347` and f_K ≤ 1.

## Other functions

| function | lines | class | |
|---|---|---|---|
| `_state` | 48-50 | glue | reads the stored state, with pressure, and prepares its coefficients for the card |
| `units` | 53-54 | glue | the names part_0, …, part_7; so p runs through 0, …, 7, each once |
| `_options` | 57-59 | glue | the five options, stored by `_run` and compared by `require_same_inputs` |
| `run` | 62-64 | glue | calls `_run` with 300 bits for Arb; the precision is restored (tested at `driver/worker.py:377`) |
| `merge` | 99-101 | glue | calls `_merge` with 300 bits for Arb (the same test at `driver/worker.py:394`) |

There is no proposal in this file, and no function that is never called.
