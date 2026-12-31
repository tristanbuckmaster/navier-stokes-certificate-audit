# data/read.py

This file opens the data files and gives their contents to all stages: the fields of the orbit (state, second model, tangents, forces, generators, adjoints, potentials), the cells and their tables, and the numbers of the theorem.
For the fields it does more than reading. The file stores only a part of the coefficients; this file adds the mirrored ones and so **fixes which exact field the numbers mean**.
Every other page that says "the stored field" means the field described here.
Nothing is rounded, with three exceptions, each correctly rounded: `c` (:772), the weights `tl` (:847), and a number written as a decimal in a JSON file.
The bytes of the files are fixed by check sums (`driver/data_hash.py`, `final.py:332-344`). A check sum says nothing about shapes or number formats; those are tested here or nowhere.
Read a second time on 29 December 2026: every section against the source, the proofs done again, the suppliers and callers at their lines. The second reader also ran the reader on small made-up fields (state and potentials) and evaluated the splines with a separate formula: partners, mirror image, common order and `half_domain` = `full_domain` agreed to rounding. That is evidence, not proof. Not checked: the data themselves (the statements "on this data" come from `LIMITS.md`, section 0), what the names of the potentials mean, and the pages of other files beyond the lines cited here.

**For all sections.**
- A line number without a file belongs to this file. A failed `require` or a Python error means that the call returns nothing.
- *Numbers.* A double is written as a hexadecimal text and read exactly (`data/exact.py:14-17`). The texts for infinity and "not a number" are accepted there too, so finiteness needs its own test. A text with more than 53 binary digits would be rounded to nearest without a message; the data mean the double that is read. A fraction "p/q" or a decimal text becomes that exact rational number; infinity, "not a number" and truth values are refused (`data/exact.py:31-42`). A number that stands in a JSON file without quotes, such as 0.1, is read as the nearest double, and its exact value is used from then on.
- If a name occurs twice in one JSON object, Python keeps the last one. This is not tested.
- *Fields.* A key is (j₁,j₂), with n = j₁+j₂ and w = j₁−j₂; it stands for e^{i(j₁α₁+j₂α₂)}. The key −k carries the complex conjugate and is never listed. A *scalar* is a term t^{e₀}(1−t)^{e₁}·x^{k_x}(1−x²)^{k_q}·S(t,x) with S = Σ c_{IJ}B_I(t)N_J(x), t = R/(R+L₀), x = cos θ. Read in `orbit/tables.py:174` and `bounds/traced_modes.py:330`: the last power is a power of 1−x², not of its root.
- *Spline space.* Breaks b₀ < … < b_N, scales s₀, …, s_N, ν jets at each break (0 ≤ ν ≤ 3), order p. Function number I = c(p−1)+a with 0 ≤ a < p−1. For a < ν it is the *jet* of order a at b_c: its a-th derivative there is s_c^{−a}, its other derivatives of order < ν are 0 at every break. For a ≥ ν it is the *bubble* number a−ν of the cell [b_c, b_{c+1}] and is 0 outside. There are N(p−1)+ν functions, of degree at most p+ν−2. *`orbit/bases.py:71-211`, page `orbit/bases.md`.*

## `_opened` (lines 91-93)

**Assumes.** Nothing.

**Concludes.** Outputs: the path, unchanged; the set `OPENED` (:76) has one more name, the path relative to the data folder. So in the process that makes the call, `OPENED` holds every data file that a function of this file opened: :98, :217, :824, :942, :973, :997, :1042, :1081, :1095. Others that open data files and add the name: `checks/data_conditions.py:1755`. `defect/reader_check.py:47-49` opens files without it, but the same unit reads the same four files through `half_domain` (:86 there).

**Not concluded.** Listings of folders and tests that a file exists are not noted. And each process has its own set: names from a child process are lost unless the child hands them back.

*Files opened in child processes* ([glue]). Only `cells/columns.py:163-188` hands the names back. Missing in the list of their unit are: the hold files read in `holds/columns.py:70`; the **model files** of the stages "leaves" (`cells/block_leaves.py:835` with `cells/leaf_setup.py:410`) and "input_checks" (`count/models_check.py:284, 339`); and in the stage "assembly", with more than one worker, the **model, hold and port files** (`assembly/skeleton_data.py:330, 317, 325`, :366-367; the caller asks for min(8, number of processors) workers, `count/assembly.py:135`). The stage "cell_suprema" reads models in child processes too (`cells/suprema_stage.py:47-52`), but its unit reads them again itself (:115 there). The test "no data file was read with two contents" (`final.py:322-323`) relies on the lists. It does harm only if a file is changed during the run. Every model, hold and port file is read and listed once in the stage "data_checks" (`data/checks_stage.py:31-43`), which comes before the four stages (`driver/stages.py:41-58`). So a change that is taken back is not seen; that it does not happen is *taken for granted* (`Audit/Common/Assumptions.md`, section 8, N9). A change that stays is not seen either, if no later unit before `final` lists the file; the lists of the stages `clauses` and `side_conditions` are compared with nothing (N27). The check sums of all data files after the run would settle it.

**Computes.** Texts only.

**Why.** By reading all lines of this file with an opening. ∎

**Used by.** All readers below; `driver/worker.py:302-307` (the list of a unit or merge), `final.py:820`, `data/checks_stage.py:22-30`, `cells/columns.py:163-188`.

**Open.** Nothing.

## `space_of` (lines 107-117)

Exact. It turns the description of a space into a tuple: the constant space with its axis t or x (*test* :109), or a spline space with breaks, ν, p, scales. Breaks and scales are the stored doubles; ν and p are whole numbers, a truth value is refused (*test* :116). **Not tested here:** order of the breaks, sizes, finiteness. **Used by.** `field_index` (:190), and so every reader of a field. **Open.** Nothing.

## `hs_direction` (lines 120-130)

Exact. For a spline space and a number `lower_end` it returns the same space. If it returns (*test* :124-128): 1 ≤ ν ≤ 3; p ≥ ν+1; at least two breaks, the first equal to `lower_end`, the last equal to 1, strictly increasing; as many scales as breaks, all finite and > 0. "Not a number" fails in each comparison. The difference of two doubles has the right sign and is 0 only if they are equal, so the test of the order is exact. *Assumption:* the argument is a spline space with whole ν, p. *Caller: `bounds/second_model_state.py:55`, with spaces from `field_index`; a constant space has two entries and stops at :121.* **Used by.** `bounds/second_model_state.py:55`. **Open.** Nothing.

## `basis_size` (lines 133-136)

Exact, in whole numbers. The number of functions of a space: N(p−1)+ν for a spline space, 1 for a constant one. *Assumption:* the space is a result of `space_of`, `_t_space` or `_x_half`, in `potentials` with a larger p. *Callers: all take it from there.* **Used by.** :292-293, 494-495, 580, 623; `data/format.py:81`, `holds/enclosures.py:132`. **Open.** Nothing.

## `degree` (lines 139-140)

Exact, in whole numbers. It gives p+ν−2, the largest degree of a function of a spline space. For p = ν+1 there are no bubbles, and the jets have degree at most 2ν−1 = p+ν−2. *Assumption:* a spline space. *Callers: :513-514 and `bounds/second_model_state.py:55` ask first.* **Used by.** The two callers. **Open.** Nothing.

## `_mesh_ok` (lines 143-149)

Exact. Input: a spline space. If the answer is *true*: as many scales as breaks; the breaks increase strictly and the last is 1; every scale is > 0; ν is 0, 1, 2 or 3; p > ν and p ≥ 2. "Not a number" gives *false* in each comparison. Without a break the call stops with an error, or gives *false* if there are scales.

*Not in the answer:* the first break (tested by the two callers), that there is at least one cell (follows there), and that the scales are finite. An infinite scale stops later with an error, when the basis is evaluated (`orbit/bases.py:100-102, 202-205`), and the clause `checks/side_conditions.py:249-253` refuses it. **Used by.** :156, :165. **Open.** Nothing.

## `_t_space` (lines 152-157)

Exact. It gives the space in t of a scalar. A constant space must be the one of t (*test* :154) and becomes a fixed tuple for "one cell [0,1], degree 0". A spline space is returned unchanged, and then `_mesh_ok` holds and the first break is 0 (*test* :156). So **0 = b₀ < … < b_N = 1 with N ≥ 1**, since the first and last break differ. **Used by.** `_half_families` (:381), `potentials` (:619): so for every scalar that `half_domain` or `potentials` returns, of every role. `holds/covers.py` and `data/format.py` use the increasing breaks for forces and generators. **Open.** Nothing.

## `_x_half` (lines 160-173)

Exact. It gives the space in x of a scalar, cut to 0 ≤ x ≤ 1, and the number M of cells left of 0. A constant space must be the one of x (*test* :163); then M = 0. For a spline space (*tests* :165, :169-172): `_mesh_ok` holds; the number of breaks is odd and the middle one is 0; b_i = −b_{2M−i} and s_i = s_{2M−i} for all i. Since the last break is 1, the first is −1 and M ≥ 1. The result has the M+1 breaks from 0 to 1 with their scales, and the same ν and p. Function number J of the half space is, on [0,1], function number J+M(p−1) of the full space. **Used by.** :382, :620. **Open.** Nothing.

## `field_index` (lines 179-205)

**Assumes.** The name is a plain name (*test* :180).

**Concludes.** One output, the table of contents of a field. If the call returns:
1. m is a whole number ≥ 3 (*test* :183). β_c, L₀, r_c are doubles. They may still be infinite or "not a number"; > 0 is tested at :239, finite at `data/format.py:96`.
2. The cut-off is missing, or a list of knots and a list of coefficients (doubles) and a degree of any type. *Its tests: `check_cutoff`.*
3. The spaces are results of `space_of`.
4. Each scalar has a key, a name, exponents (e₀,e₁), k_x, k_q, the numbers of its two spaces, and the start and count of its entries. All except the name are whole numbers (*test* :194-196). The two space numbers exist, start and count are ≥ 0 (*test* :197-199).

**Not concluded.** Which names and keys occur, the signs of the exponents, that the space called "t" is one of t, that two scalars do not use the same entries, and that every entry of the file belongs to a scalar. The readers below test the first three.

**Computes.** Texts to numbers, exactly.

**Why.** These are the tests. ∎

**Used by.** `half_domain`, `full_domain`, `potentials`; directly `data/format.py:95`, `checks/side_conditions.py:281, 536, 545, 555, 632`, `checks/data_conditions.py:83, 126, 407, 1099, 1735`, `checks/clauses.py:701`, `defect/ranges.py:302`, `holds/enclosures.py:120`, `models/stage.py:212`, `bounds/second_model_state.py:70, 142`.

**Open.** Nothing.

## `field_entries` (lines 213-224)

Exact. It gives the three arrays of a field: row numbers and column numbers (whole numbers with 16 bits) and values (pairs of doubles). They are one-dimensional and equally long (*test* :219-223); the number format is tested too, so nothing is converted. The arrays are views of the file: their contents are read when they are used. Ranges and finiteness are not tested here. **Used by.** `half_domain` (:353), `full_domain` (:473), `potentials` (:591), which test them; also `checks/data_conditions.py:129, 1100`, `checks/clauses.py:702`, `defect/ranges.py:302`, `holds/enclosures.py:122`, `bounds/second_model_state.py:71`, where the caller sees to it. **Open.** Nothing.

## `_entries_of` (lines 227-234)

Exact. It gives copies of the entries of one scalar: row numbers, column numbers (64 bits), values. They lie in the file: *test* :231 for the end; start and count are ≥ 0 by `field_index`, conclusion 4. *Assumption:* arrays and scalar belong to the same field. *Callers: :386, 496, 631.* Ranges and finiteness are tested by these callers, not here; see there which entries are dropped before the test. **Used by.** The three callers. **Open.** Nothing.

## `_constants` (lines 237-243)

Exact. It gives (m, β_c, L₀, r_c) and the cut-off under other names. If it returns, L₀ > 0 and r_c > 0 (*test* :239; "not a number" fails, +∞ passes). The degree of the cut-off goes through a conversion to a whole number; `check_cutoff` tests in the stage "format" that it is one. **Used by.** :352, :592. **Open.** Nothing.

## `_entities` (lines 250-265)

**Assumes.** The space is a result of `_t_space` or `_x_half`, and 0 ≤ I < N(p−1)+ν for each given number I. Two callers:
- *Caller `close` (:301-302): the spaces come from `_t_space` and `_x_half`; the numbers are tested at :296.*
- *Caller `checks/data_conditions.py:1112`, for the force and adjoint fields. The numbers: test :497 in `full_domain`, which the stage "format" runs for every stored entry of these fields (`data/format.py:113, 40-42`).* The test :296 does not cover them: for a key with j₁ = j₂ or n = 0 the entries with x < 0 are dropped before it (:403-404), but they do enter at `checks/data_conditions.py:1112`. *The space comes there directly from `field_index`. That `_t_space` accepts it is a data check: `half_domain` for the same fields in the stage "reader_check" (`defect/reader_check.py:86, 104-111`).*

**Concludes.** Four outputs, one number for each I. For a constant space all are 0. For a spline space write I = c(p−1)+a:
1. *Entity:* 2c for a jet, 2c+1 for a bubble. So 0 ≤ entity ≤ 2N, and functions of different breaks or cells have different entities.
2. *First and last cell:* c−1 and c for a jet, c and c for a bubble, each cut to 0..N−1. **Function I is 0 outside the cells first..last.**
3. *Degree:* a number that is at least the degree of function I on each cell: 2ν−1 for a jet, ν+a for a bubble.

**Computes.** Whole numbers only.

**Why.** p > ν gives ν ≤ p−1, so each I has one c and one a. A jet at b_c is not 0 only on the cells that touch b_c. These are c−1 and c; for c = 0 only cell 0 is left, for c = N only N−1, as the cut says. A number with c = N has a < ν, so it is a jet. A bubble with place a is (1−y²)^ν times a polynomial of degree a−ν, together ν+a; a jet comes from 2ν end conditions (`orbit/bases.md`, `hermite_exact`). ∎ `check_sums_k4` in `checks/data_conditions.py` calls this same function, so that check would not see an error here. The argument above does not use that check.

**Used by.** `close` (:301-302), `checks/data_conditions.py:1112`.

**Open.** Nothing.

## `_Family.add` (lines 276-282)

A *family* is the set of all scalars of one field with the same name, spaces, exponents, powers and type (type 1 if n ≠ 0, type 0 if n = 0). It has one list of coefficients c_{IJ} for each of its keys.

Exact. Input: a key and three arrays I, J, values. It returns nothing. A key that the family has already stops the call (*test* :277). Otherwise the key gets the next place in the list `keys`, also if all its values are 0, and the triples (I, J, value) with value ≠ 0 are kept. "Not a number" counts as ≠ 0 (:278), so it is kept, and `close` refuses it. *Assumption:* the three arrays are equally long. *Callers: :393, 404, 421, 646, 662, 666, 669; each takes parts of one scalar with one mask.* **Used by.** These callers. **Open.** Nothing.

## `_Family.close` (lines 284-340)

**Assumes.**
- The spaces are results of `_t_space` and `_x_half`. *Callers :381-382, 619-625. In `potentials` p is replaced by a larger number; `_mesh_ok` stays true.*
- The entries were stored by `_Family.add`.

**Concludes.** One output, a table; the stored pieces are given up (:291). If it returns:
1. *Keys.* No key occurs twice in the family (`_Family.add`). K is the place of the key in the list `keys`. A key whose coefficients are all 0 stays in the list.
2. *Coefficients.* Every stored value is finite and ≠ 0 (*test* :294; "≠ 0" at :278 keeps "not a number", which then fails). I and J lie in the spaces (*test* :296). **No triple (key, I, J) occurs twice** (*test* :309). n is their number. The values are the given doubles, only their order changes.
3. *Order.* The arrays K, I, J, V are sorted by entity E = E_t·(2N_x+1)+E_x, then key, then I, then J. `ptr`[E] is the first place with entity ≥ E, for E = 0, …, (2N_t+1)(2N_x+1).
4. *Cells.* `act`[c_t, c_x, key] is true **exactly** if some stored coefficient of that key belongs to a function pair whose cells contain (c_t, c_x). Where it is false, the scalar of this key is 0 on the cell.
5. *Degrees.* `deg`[0] and `deg`[1] at a cell are at least the degrees in t and in x of every stored function pair there, over all keys. 0 if there is none.
6. *Origin.* `order_origin` = v is the smaller of ν_t and the smallest stored I; it is 0 for a space constant in t and for an empty family. On the first cell in t, every S of the family is t^v times a polynomial.
7. *Pressure.* For a pressure with n = 0 and e₀+v = 0: for each key, S(0,x) is one number for all 0 ≤ x ≤ 1 (*test* :325-333). **The powers k_x and k_q are not looked at**, see `potentials`.

**Computes.** Whole numbers, comparisons, sorting. The sort number is below 2⁶² (*test* :305, in Python's unlimited whole numbers), so it cannot overflow in 64 bits. K, I, J are stored with 32 bits. They fit: rows and columns come from 16-bit numbers. In `potentials` I = c(p−1)+a grows to c(p′−1)+a < 2¹⁵·p′. This passes 32 bits only for p′ ≥ 2¹⁶, and for such an order the basis could not be formed (`orbit/bases.py:165-177` makes p+ν−1 exact polynomials).

**Why.** 3: the sort number is the place of (E, key, I, J) in a box, so its order is that of the four numbers, and equal numbers mean equal entries. Hence 2. 4 and 5: `_entities`; first and last cell differ by at most 1, so the four combinations at :316-320 are all cells of the pair. 6: at t = 0, function I < ν_t vanishes to order exactly I and all others to order ≥ ν_t (`orbit/bases.md`, `hermite_exact`, item 5). 7: if e₀+v = 0, then only I = 0 has a value at t = 0. The columns with this row must be numbers of values (jets of order 0), all N_x+1 of them, with equal coefficients; "not a number" fails. The sum of all functions "value 1 at one break" has value 1 and derivatives 0 at both ends of each cell, and degree ≤ 2ν_x−1, so it is 1 (ν_x ≥ 1 by :395). ∎ (Point 7 is not enough for potentials; see `potentials`, Why.)

**Used by.** :426, 672. The table goes to `orbit/families.py:81-89`.

**Open.** Nothing.

## `half_domain` (lines 343-355)

Exact. Output: the constants m, β_c, L₀, r_c (L₀, r_c > 0, `_constants`); the word `form`, **always "rot"** (:354); the cut-off or nothing; the families of `_half_families` for all scalars of the field, **the pressure included**; and the number of coefficients. So the field is returned exactly, with its partner keys, under the conclusions 1-9 there. `extra_decay` changes only the test 8.

*Not tested here:* `check_cutoff` (it runs in the stage "format"), that L₀, r_c, β_c are finite (`data/format.py:96`), and that two fields have the same constants (the callers that join several fields compare them: `defect/defect.py:354-357`, `adjoint/adjoint_stage.py:68-71`, `adjoint/norms_stage.py:62`, `adjoint/second_model.py:53`).

*A second program reads the same files* and compares keys and coefficients bit by bit, for the state, the second model, tangents, forces, generators and adjoints (`defect/reader_check.py:81-111`). It does not look at the potentials. It shares the operation of `_alternating` with this file.

**Used by.** `defect/defect.py:345` (state and tangents d = 0, forces 1, adjoints 2), `defect/projected_stage.py:50`, `adjoint/second_model_stage.py:16-17`, `adjoint/norms_stage.py:32, 35, 41, 45, 46`, `adjoint/adjoint_stage.py:56, 58` (0), `:60, 62` (2), `defect/reader_check.py:86`.

**Open.** Nothing.

## `_alternating` (lines 358-360)

Exact by intention. For a jet of order a it gives (−1)^a, for a bubble number k it gives (−1)^k, as a double. NumPy's power with base −1.0 is exactly 1 or −1 for whole exponents. *Specification: `Audit/Common/Assumptions.md`, section 8, L8; source of NumPy 2.5.5 with Intel's SVML, and of the GNU C library; a trial on the processor model and with the versions of the certified run agrees (`Audit/Common/Sources.md`, L8).* The second reader (`defect/reader_check.py:41`) uses the same operation, so the comparison would not see an error of it. The arguments whose result is used are whole numbers ≥ 0. For the state, the second model, tangents, forces and adjoints they are at most 48 (`defect/ranges.py:51, 298-303`). For generators and potentials only the 16-bit format of the file limits them.

*Why this is the right sign:* the mirror image x → −x sends the jet of order a at b_c to (−1)^a times the jet of order a at −b_c, because the a-th derivative changes sign a times and the scales are symmetric. It sends bubble k to (−1)^k times bubble k of the mirrored cell (`orbit/bases.md`, `hermite_exact`, item 4, which the program tests).

**Used by.** :423, 651.

**Open.** Nothing.

## `_parity` (lines 363-365)

Exact. For a sign and whole numbers a ≥ 0 it gives sign·(−1)^a as whole numbers; it asks whether a is even and uses no power. *Assumption:* a is the order of a jet at x = 0. *Callers: they take only the numbers from M(p−1) to M(p−1)+ν−1, less M(p−1).* **Used by.** :407, 653, in the tests on the plane x = 0. **Open.** Nothing.

## `_half_families` (lines 368-441)

**Assumes.** `ix` and `arrays` come from `field_index` and `field_entries` of the same field. *Callers :353, :680.* The sign is as in `_alternating`.

**Concludes.** One output, the list of closed families (`_Family.close`) of the given scalars, on 0 ≤ x ≤ 1. No two have the same signature (they are kept under it, :389). If the call returns, then for each stored scalar:
1. *Keys* (*tests* :376-379). n > 0, or n = 0 and j₁ ≥ 0; and j₁ ≥ j₂. So n ≥ 0, and for n = 0 the key is (j,−j) with j ≥ 0. The names are u_r, u_θ, pressure for n ≠ 0 and ψ, ω, swirl, pressure for n = 0. The type is 1 exactly if n ≠ 0 (:388).
2. *Partner.* For n ≠ 0 and j₁ > j₂ the key (j₂,j₁) is added to the same family. So the result has all keys with n > 0 and, for n = 0, one of k and −k. **It never has both k and −k for k ≠ 0.** The same key can be in several families; the field is the sum.
3. *Mirror image.* With σ = +1 for u_r and pressure, σ = −1 for u_θ, ψ, ω, swirl, let A_k(t,x) be the amplitude of the scalar with all its powers. The stored numbers give A_k on −1 ≤ x ≤ 1 for j₁ > j₂, n ≠ 0, and the partner on 0 ≤ x ≤ 1 is A_{(j₂,j₁)}(t,x) = σ·conj A_{(j₁,j₂)}(t,−x). For a self-paired key (j₁ = j₂, or n = 0) only the numbers for x ≥ 0 are used, and the field on x < 0 is **defined** by the same rule: A_k(t,−x) = σ·conj A_k(t,x) for j₁ = j₂, and A_k(t,−x) = σ·A_k(t,x) for n = 0 (there conj A_k belongs to the key −k). So **the whole field on x < 0 is the mirror image of the field on x ≥ 0**: summed over all keys, also the −k, each scalar f satisfies f(t,−x,−α₂,−α₁) = σ·f(t,x,α₁,α₂). A supremum over x ≥ 0 and all angles is therefore one over the whole sphere, and an integral over x ≥ 0 is half of the whole.
4. *It fits at x = 0.* For a self-paired key the jets at x = 0 satisfy this rule exactly (*test* :405-414), so S has ν−1 continuous derivatives across x = 0. The key (0,0) is real (*test* :415, also for the entries left of 0). Entries with x < 0 of a self-paired key are ignored without a message; of these only the column number is tested (:400), and for the key (0,0) the imaginary part. `full_domain` tests all of them, for the fields that it reads.
5. *Values.* The coefficients are the stored doubles, for the partner times ±1 and conjugated. This is exact.
6. *Terms constant in x* occur only for ψ with k_x = 1, k_q = 0 (*test* :390-392). They are passed on unchanged; the rule in 3 holds for them.
7. *Depths* (*test* :395). Other scalars are splines in t and x with (ν_t, ν_x) ≥ (3,2) for u_r, (2,3) for u_θ, (3,3) for ψ, (2,2) for ω and swirl, (1,1) for pressure. So S has at least ν−1 continuous derivatives.
8. *Powers.* e₀, k_x, k_q ≥ 0 (*test* :385). With d = `extra_decay`: e₁ ≥ 1+d, for ω 2+d, for pressure 2 (*test* :429-433).
9. *Origin and axis* (*test* :434-439), v as in `close`: e₀+v ≥ 2 for u_r, u_θ, ψ, swirl; ≥ 1 for ω and for the terms constant in x; ≥ 1 for a pressure with n ≠ 0. k_q ≥ 2 for u_r, u_θ; ≥ 1 for a pressure with n ≠ 0. A term constant in x is constant in t, too, or has ν_t = 3. For a pressure with n = 0 see `close`, item 7.

**Computes.** Whole numbers, copies, products with ±1, conjugates.

**Why.** Let M be the number of cells left of 0. The numbers J ≥ M(p−1) are those that are not 0 on x > 0, and the shift by M(p−1) numbers them in the half space (`_x_half`). The numbers J < M(p−1)+ν are those that are not 0 on x < 0. The mirror image of place a in cell c is place a at break 2M−c (jet) or in cell 2M−1−c (bubble), with the sign of `_alternating`; after the shift, break M−c and cell M−1−c. The factor x^{k_x} gives (−1)^{k_x}, included at :387. Then S′ = σ(−1)^{k_x}·conj S(·,−x), as in 3. The formula for f is the sum over all keys: the change (α₁,α₂) → (−α₂,−α₁) sends e^{i(j₁α₁+j₂α₂)} to the conjugate of e^{i(j₂α₁+j₁α₂)}. For 4: at x = 0 the rule asks a jet of order a with sign s_a = σ(−1)^{k_x+a} to equal s_a times its conjugate (n ≠ 0) or s_a times itself (n = 0). So it is real or imaginary, or it is 0 if s_a = −1. This is the test. For 6: σ(−1)^{k_x} = 1 for ψ with k_x = 1. ∎

**Used by.** `half_domain` (:353), `potentials` (:680, only for pressures, d = 0).

**Open.** Nothing.

## `flip_map` (lines 444-461)

Exact. For a space in x with n functions it gives, for each number J, the number of its mirror image and a sign +1 or −1 (whole numbers): N_J(−x) = sign·N_{image}(x). A constant space has the image 0 with sign 1. *Assumptions:* breaks and scales are symmetric (*test* :452; "not a number" fails); p > ν, and n is the size of the space (*callers* :504 with `basis_size`; `bounds/second_model_state.py:119` after `hs_direction`; `holds/enclosures.py:132`, which uses only the image). The order of the breaks is not tested here. The reason is that of `_alternating`; the image of the image is the number itself. **Used by.** The three callers named. **Open.** Nothing.

## `full_domain` (lines 469-537)

**Assumes.** The spaces have increasing breaks and p > ν, and the space in x has a break at 0. *Not tested in this function: with an even number of breaks a cell lies across x = 0, and its bubbles would pass as functions on x ≥ 0. Data check: `_mesh_ok` and `_x_half` through `half_domain`, for every scalar of the same fields in the stage "reader_check" (`defect/reader_check.py:86, 104-111`); for the second model also `hs_direction`.*

**Concludes.** One output: for each key a table name → list of terms, on the whole interval −1 ≤ x ≤ 1. It describes the same field as `half_domain`, for the same keys: the stored ones and, for n ≠ 0 and j₁ > j₂, the partner (j₂,j₁). If the call returns:
1. *Keys* (*tests* :482-483, 489): as in `_half_families`, 1. For n = 0 the condition j₁ ≥ j₂ follows.
2. *Each term* has e₀, e₁, k_x, k_q, the two spaces (constant ones on their own axis, *test* :492), the degrees p+ν−2 (0 for a constant), w = j₁−j₂ (for the partner −w), the shape, and rows, columns, values sorted by row, then column.
3. *Coefficients:* inside the spaces (*test* :497), no pair (row, column) twice in a stored scalar (*test* :498), finite (*test* :500), and ≠ 0 (:502-503). They are the stored doubles or ±1 times them or their conjugates.
4. *Self-paired keys.* Only the numbers J with image ≤ J are used, that is the functions on x ≥ 0. On the plane x = 0 the rule of the mirror image holds exactly (*test* :519). The part for x < 0 is made by the rule. For the key (0,0) the kept values are real (*test* :522).

**Not concluded.** Signs of the exponents (`data/field_guards.py:29`), orders at the origin and depths (`data/field_guards.py:21-43`), that a constant in x occurs only for ψ, and that two terms of one key have different exponents; terms add.

**Computes.** Whole numbers; products of a double with ±1; conjugates. The signs are whole numbers and use no power of a double.

**Why.** For a self-paired key, image(J) ≤ J means J ≥ M(p−1), since the image of a jet at break c lies at 2M−c and that of a bubble in cell c lies in 2M−1−c. Equality holds exactly for the jets at x = 0. The rest is `_half_families`, 3 and 4. ∎

**Used by.** `data/format.py:113`, `holds/enclosures.py:121`.

**Open.** Nothing.

## `vanishing_order_at_origin` (lines 540-548)

Exact. For a term of `full_domain` it gives v, the smallest row that occurs, but at most ν_t; ν_t if there are no entries; 0 for a term constant in t. On the first cell S is t^v times a polynomial (`close`, 6). For an empty term every v would be true. **Used by.** `data/field_guards.py:35`, `data/format.py:71`. **Open.** Nothing.

## `check_cutoff` (lines 563-574)

Exact. It returns nothing. If it returns, for the cut-off with knots, whole degree d (*test* :567) and coefficients: as many coefficients as knots less d+1; the knots do not decrease; for d ≥ 0, the first d+1 knots are 0 and the next is > 0, the last d+1 are 1 and the one before is < 1; all coefficients lie in [0,1]. "Not a number" and infinity fail. So 0 ≤ χ ≤ 1 on [0,1], as a mean of the coefficients.

*It does not exclude a negative degree.* Example: d = −2 with the knots 0, 1 and three coefficients passes. *Data check: d ≥ 3 is tested at `data/field_guards.py:53-56`, called for the same cut-off at `data/format.py:105`.* **Used by.** `data/format.py:101`; the stages that use a cut-off need the stage "format" (`driver/stages.py`). **Open.** Nothing.

## `potentials` (lines 587-683)

**Assumes.**
- `p_max` is not given. *Caller `adjoint/adjoint_stage.py:64`, the only one.*
- The sign is as in `_alternating`.

**Concludes.** Two outputs. The first has the constants, the cut-off and the families of the potentials Θ, Φ, f ("flux"); the second has the constants, the word "rot", the cut-off, and the families of the pressure that is stored with them. If the call returns:
1. *Names and keys* (*tests* :612, 617). The names are Theta, Phi, flux_r, flux_theta, each with the part plus, minus or z; what they mean as components is defined in `adjoint/adjoint_defect.py`. n > 0 and j₁ ≥ j₂, or n = 0 and j₁ ≥ 0. For n = 0 only plus and z are stored. No key twice in one family (:277); never both k and −k for k ≠ 0.
2. *Spaces* (*tests* :619-621, 628). Splines in t and x with `_t_space` and `_x_half`; depths (ν_t,ν_x) ≥ (2,2) for Θ and Φ, (1,0) for flux_r, (0,1) for flux_theta. e₀, e₁, k_q ≥ 0 and k_x = 0. All entries lie in their spaces (*test* :632).
3. *One order.* All p in t are replaced by the largest one that occurs (at least 3), and the same in x. **The functions do not change**, only their numbers.
4. *Partners.* Let s = +1 for plus and minus, −1 for z, times −1 for flux_theta. For n ≠ 0, j₁ > j₂: F_{(j₂,j₁)}(t,x) = s·conj F_{(j₁,j₂)}(t,−x), for each part. For n = 0 the part minus is made: F⁻(t,x) = s·F⁺(t,−x) for j₁ > 0 and F⁻ = conj F⁺ for (0,0). The field on x < 0 is the mirror image by the same rule. At x = 0 this fits: *tests* :655-660 for j₁ = j₂ and for the part z with n = 0; for a pair of different keys or parts all entries left and right are used, and nothing has to fit.
5. *Close,* items 1-6. In addition `order_one` = v₁: the smallest order of a jet at t = 1 that occurs, at most ν_t. On the last cell in t every S of the family is (1−t)^{v₁} times a polynomial.
6. *Decay and origin* (*test* :675-678). e₁+v₁ ≥ 1 for Φ, ≥ 2 for the others. e₀+v ≥ 2 for Θ and Φ; for the flux nothing. If n ≠ 0: k_q ≥ 1, or no coefficient lives in the last cell in x.
7. *Pressure.* `_half_families` with d = 0, so e₁ ≥ 2; n ≠ 0: k_q ≥ 1 and e₀+v ≥ 1; n = 0: item 7 of `close` only.

**Not concluded.** That the constants are finite and those of the state: *test `adjoint/adjoint_stage.py:68-71`*, where "not a number" fails; the state has finite ones. The cut-off is passed on without `check_cutoff`; the adjoint stage uses that of the state (:65, 94 there). That Θ, Φ, f are potentials of anything. The defect is computed from them, with a remainder that contains every difference (`adjoint/adjoint_defect.md`), so any stored numbers are allowed. No second program reads them; the meaning is fixed here. A key that occurs in two families is refused by the clause `checks/side_conditions.py:540-547`, not here.

**Computes.** Whole numbers, products with ±1, conjugates.

**Why.** 3: bubble k of a cell is c_k(1−y²)^ν P_k(y) and the jets have degree ≤ 2ν−1; neither depends on p (`orbit/bases.md`, `hermite_exact`). So place a in cell c keeps its function if I = c(p−1)+a becomes c(p′−1)+a; the unused places get no entry. a < p−1 ≤ p′−1, so c and a are read off again. The number of a jet at the last break becomes N(p′−1)+a. 4: as in `_half_families`. 5: at t = 1 the last ν_t numbers are the jets; a jet of order o vanishes there to order o, everything else to order ≥ ν_t. ∎

*The pressure of a potential with n = 0* (an argument by hand, no Lean). Nobody tests k_x = 0 and k_q = 0 when e₀+v = 0 (:325-333, 680). The stage "format" does not read the potentials, and the clause on pressures passes over n = 0 (`checks/data_conditions.py:1725`). *Example:* key (0,0), e₀ = 0, e₁ = 2, k_x = 2, k_q = 0, S = 1. This is π = (1−t)²x². At the origin its limit is 1 along the axis and 0 across it. *Who relies on it:* ∇π is a part of the remainder in `adjoint/adjoint_defect.py` (:270, 300 there), and it must not change the pairing with a field v of divergence 0. *Can the run reach it:* not known; the index files of the potentials tell it. **It does no harm**, by the following argument.

*∫∇π·v = 0 for div v = 0, v in L⁶, ∇v in L².* Each term of π is bounded. It is Lipschitz on every region away from the origin and from infinity: S is continuous and piecewise polynomial (depths ≥ 1), and for n ≠ 0 the factor 1−x² makes the φ-derivative bounded at the axis. The phase of a key depends on R only through e^{iwΦ(R)} with |R·Φ′(R)| ≤ |β_c| (`orbit/cell_grid.py:57-61`; where the cut-off χ is not 0 the phase has one more part from κ, but there all keys of these pressures have w = 0, *test* `adjoint/adjoint_defect.py:271-274`), so it changes the size of R·∇π by a bounded multiple of |π| only. Hence |∇π| ≤ C/R near 0. At infinity π = O(R⁻²) and ∇π = O(R⁻³), because e₁ ≥ 2. So ∇π is in L^{6/5} and the integral exists. Between two spheres of radius r and R′ it equals the two boundary terms, for almost every r and R′. Here is why: on this region π is Lipschitz and v has a gradient in L², so πv has an integrable gradient, and div(πv) = ∇π·v since div v = 0. The divergence theorem holds for such fields, and on almost every sphere their boundary value is their restriction. The radii left out have length 0, and the two sequences below can avoid them. Near 0, the term is at most C·(4πr²)^{1/2}·(∫_{S_r}|v|²)^{1/2}. If it stayed above c > 0 for all small r, then ∫_{S_r}|v|² ≥ c²/(4πC²r²), which is not integrable at r = 0, although v is square integrable there. So the term tends to 0 along some sequence r → 0. At infinity it is at most C·R′^{−1/3}·(∫_{S_{R′}}|v|⁶)^{1/6}, up to a constant, and this tends to 0 along some sequence. ∎ The continuity of π at the origin is not used.

**Used by.** `adjoint/adjoint_stage.py:64`.

**Open.** Nothing.

## `decode` (lines 691-703)

Exact. It goes through a JSON value. A name of whole numbers with commas becomes a tuple of whole numbers. A text that is entirely a hexadecimal double becomes that double (also infinity and "not a number"); a text "p/q" becomes the exact fraction. Everything else stays: whole numbers, plain JSON numbers (doubles), other texts. If two names become the same tuple, the last one counts; this is not tested. **Used by.** Every count file (:821), `checks/side_conditions.py:240`. **Open.** Nothing.

## `Data.orbit_parameters` (lines 766-781)

Exact, except `c`. k is a whole number ≥ 1 (*test* :769). d_a, λ̄, λ̄⁰, U, s, κ_b are exact fractions. d_a has k entries, λ̄ is k × k, λ̄⁰ has k entries (*test* :774). `c_exact` is a k × k table of fractions, each 0 or at least 2⁻¹⁰²² in size (*test* :777-780). `c` is the table of the nearest doubles; so each has a relative error of at most u = 2⁻⁵³, and a number too large for a double stops the call. The size of U is not tested here (`final.py:612`).

**In Lean.** `data.read.Data.orbit_parameters.contract` (`data/read.lean`), for the table `c` alone: if the call returns, each entry is finite and is the rounding to nearest of its fraction, with a relative error of at most u, and the fraction is 0 or of size at least 2⁻¹⁰²². Not in Lean: reading the file and the other entries.

**Used by.** `_parameters` (:1129), `data/checks_stage.py:23`. **Open.** Nothing.

## `Data.field_names` (lines 787-798)

Exact. The sorted list of the folders in `orbit/fields`. If it returns, these are exactly: state, surrogate, and for each role tangent, force, generator, adjoint, potentials the numbers 01 to k; each is a folder (*tests* :793, 796). Hidden names are passed over. **Used by.** `checks/side_conditions.py:542`, `checks/data_conditions.py:73, 1735`, `holds/enclosures.py:242`, `adjoint/norms_stage.py:40`. (`adjoint/adjoint_stage.py:37` and `data/format.py:37` are other functions of the same name.) **Open.** Nothing.

## `Data.cells` (lines 826-836)

Exact. A new table at each call, so a caller that changes it changes nothing for others. Each cell is a triple of whole numbers and occurs once (*test* :831); the table has the order of the file. The entries of a cell and H₀, Lmax, q, m, a are decoded; their types, signs and sizes are not tested here. *Tests elsewhere:* the boxes against the quadtree (`cells/skeleton.py:28-31`), and the page of each user. **Used by.** About 35 places, among them `cells/leaf_setup.py:382, 423`, `cells/suprema_stage.py:48, 103`, `weights/stage.py:25`, `holds/stage.py:33, 58`, `models/stage.py:88, 112, 182`, `count/models_check.py:349`, `count/count.py:332`, `checks/clauses.py:432, 507, 632, 798, 860, 894`. **Open.** Nothing.

## `Data.certificate_cells` (lines 838-847)

**Assumes.** Nothing.

**Concludes.** One output with five entries. If the call returns:
1. **Each cell occurs once** (*test* :831), always in the same order: sorted by (level, i, j) (:840).
2. `box`, `J`, `fac` are the boxes, the numbers J and the factors `taufac` **without loss**: J is whole, the others equal a double (*test* :841-843, exact comparisons; "not a number" fails). Infinity would pass for a box or a factor; *finite: test `defect/projected_stage.py:33-37`*.
3. `tl`[l] is **the double nearest to τ^π_l**, for all stored l, from the exact fraction. An overflow stops the call.
4. q is the stored q, not tested here (`defect/projected_stage.py:39`).

The nearest double can be below τ^π_l by u·τ^π_l, if it is at least 2⁻¹⁰²²: *data check `checks/data_conditions.py:1610`*. The user has to pay this, see `defect/projected_stage.md`.

**Computes.** One rounding to nearest for each entry of `tl`. The quotient of Python's fractions is rounded correctly. *Specification: Python.*

**Why.** These are the tests. ∎

**In Lean.** `data.read.Data.certificate_cells.contract` (`data/read.lean`), for the entry `tl` alone: each `tl`[l] is finite and is the double nearest to τ^π_l. If `tl`[l] ≥ 2⁻¹⁰²², then `tl`[l] ≥ (1−u)·τ^π_l, and τ^π_l·f ≤ `tl`[l]·RN(f·(1+2⁻²²)) for every double f in [2⁻¹⁰²², 1]; the last factor is the product of `defect/projected_stage.py:43`. The data τ = 400 meets the hypothesis. Not in Lean: reading the file, the other entries, the order and the tests of the cells.

**Used by.** `defect/projected_stage.py:28`.

**Open.** Nothing.

## `Data.hold_error_modes` (lines 849-854)

Exact. It gives a whole number J′ ≥ 0 for exactly the cells of the mesh (*test* :851-853). J′ ≤ J is tested by the caller (`holds/stage.py:62`). **Used by.** `holds/stage.py:61`. **Open.** Nothing.

## `Data.errors` (lines 856-869)

Exact. It gives the table of budgets, decoded, with two more entries: W, the list of harmonics (n,l), and for each cell the list of its *folded* harmonics. The table of marks has the format "true or false" and the shape cells × harmonics (*test* :865), and row number K belongs to cell number K in **sorted** order (:863, 868). Nothing here tests that the file was written in this order. *`count/models_check.py:119-125` tests for each cell that its kept and folded harmonics are disjoint and together give all; a wrong order would fail there unless the lists agree.* The budgets carry no suprema (*test* :859). Their types and signs are not tested here. **Used by.** `cells/leaf_setup.py:409, 425`, `checks/mode_rule_stage.py:19`, `checks/side_conditions.py:675`, `checks/clauses.py:917`, `count/models_check.py:350`, `count/assembly.py:89`, `count/count.py:332`, `holds/stage.py:63`, `models/stage.py:184`. **Open.** Nothing.

## `Data.weights` (lines 871-897)

**Assumes.** Nothing.

**Concludes.** One output, the table of the mode weights: the entries of the JSON file, decoded, and the arrays of the second file. If both have the same name, the array counts. Five names are changed (:883-885); in particular `corU` becomes `grade_l` and `corM` becomes `grade_shift`. If the call returns, with L = number of levels + 1 and n = number of cells:
1. `cells.json` lists the cells in sorted order (*test* :887), and `cell_column` gives cell number K the column K.
2. The shapes: base (5, L, L, n), `grade_l` and `grade_shift` (depth classes, 4, L, n), top block (n) (*test* :891-895).

**Not concluded.** Finite entries (*`checks/side_conditions.py:268-272`, `weights/tail.py`*). That the columns of the file were written in sorted order cannot be seen here; the tests of the weights on each cell use the same columns as the leaves. **And the number format.**

**Computes.** Nothing is changed or converted.

**Why.** These are the tests. ∎

**Used by.** `cells/suprema_stage.py:100`, `cells/leaf_setup.py:409, 424`, `checks/mode_rule_stage.py:27`, `checks/clauses.py:432, 507, 801`, `checks/data_conditions.py:630`, `weights/stage.py:25`, `data/checks_stage.py:24`.

**Open.**
- **[warning]** *The number format of `base`, `grade_l`, `grade_shift` is not tested.* The cells, and the test of the row, add in the format of the file (`cells/mode_weights.py:33-43`). `exterior/labels.py:77-79, 95-105` converts to 64 bits first and adds then. With 64 bits both do the same operations and get the same bits. With 32 bits they do not. *Example:* base value 1, graded part 2⁻²⁴: the tested row is 1, the labels use 1+2⁻²⁴. The difference can be a few 10⁻⁷ of the entries; the reserve of the labels is about 10⁻¹¹. *Who relies on it:* the labels (`exterior/stage.py`, `checks/clauses.py:507`), and so the count. The cells and the test of the row are not affected, since they use the same function. *Can the run reach it:* **no, on this data.** The three arrays have 64 bits (LIMITS.md, section 0: read in the header of the file). The program does not test it; one line like :903 would.

## `Data.weights_low` (lines 899-908)

Exact. The low table: values with 64 bits and shape (depth cap + 1, 5, cells), different cells, each with its column (*test* :903-906). `top_block` and `depth_cap` are passed on. Finite entries are not tested here (`checks/side_conditions.py:268-272`). **Used by.** `checks/clauses.py:433`, `checks/data_conditions.py:631`, `weights/stage.py:30`. **Open.** Nothing.

## `Data.leaf_ranges` (lines 910-919)

Exact. The list of ranges of blocks, each with first ≤ last (*test* :912), and for some a list of cells, each a tuple of whole numbers. **Not tested:** that such a tuple has three entries, that a cell occurs only once in such a list, that the ranges cover the blocks, that the names are cells of the mesh. *The assembly needs lists without a repeated cell. On this data no cell occurs twice (`Audit/Common/Assumptions.md`, section 8, N27).* **Used by.** `count/leaf_stage.py:23`, `count/tree_stage.py:66`, `driver/run.py:206`. **Open.** Nothing.

## `Data.block_options` (lines 925-930)

Exact. For a block l it gives the options of the run of blocks that contains |l|, and the numbers of hold folders and port folders of that run. **Exactly one** run contains |l| (*test* :928). The contents are not tested here. Two blocks of one run get equal options, so the leaves and the count read the same. **Used by.** `cells/leaf_setup.py:365, 380, 416`, `checks/mode_rule_stage.py:22, 26`, `count/assembly.py:100`, `count/count.py:291`, :933, :1012. **Open.** Nothing.

## `Data.elimination_order` (lines 935-939)

Exact. For a block l it gives the elimination tree of the range of blocks that contains |l|. **Exactly one** range contains |l| (*test* :938). The tree itself is not tested here. **Used by.** `count/tree_stage.py:182`. **Open.** Nothing.

## `Data.model_harmonics` (lines 941-944)

Exact. The list of harmonics (n,l) of the model of a cell, in the order of the file, without the arrays. It is the same list from the same member of the same file as in `Data.model`; a harmonic listed twice stays twice here. **Used by.** `checks/underflow_stage.py:29`, `checks/side_conditions.py:410`. **Open.** Nothing.

## `Data.model` (lines 946-956)

Exact. The model of a cell: for each harmonic (n,l) of the list in the file the arrays W, O, S, G. If it returns, each listed harmonic has exactly these four, and the file has no member of another kind or of a harmonic that is not listed (*tests* :952, 954). A harmonic listed twice counts once. Two spellings of one member, such as W_1_2 and W_01_2, are not refused; the later one counts, for all users alike. The arrays are unchanged; number format, shape and finiteness are not tested here. *Tests: `count/models_check.py:99-102`, `checks/data_conditions.py:1747-1762` and the function after it.* **Used by.** `cells/suprema_stage.py:52, 115`, `cells/leaf_setup.py:410`, `assembly/skeleton_data.py:330`, `count/models_check.py:339`, `models/stage.py:123`, `data/checks_stage.py:33`. **Open.** Nothing.

## `Data.hold_index` (lines 968-978)

**Assumes.** Nothing.

**Concludes.** One output for one cell: the lists of the modes (n,l) for the three kinds b, Xb, Xc, or "nothing" if no file has the name of the cell.
1. Another kind, or a mode twice in one kind, is refused (*test* :976).
2. If this function and `Data.hold` both return, **they give the same modes for each kind.**

**Not concluded.** That a file whose name is no cell is noticed. Only the number of files is tested, 1334 (:964). So a file with a wrong name would make its cell "without holds". *Caught by `holds/columns.py:34-45, 75-77`: there the columns of every cell of the mesh are computed again and compared with `Data.hold`, and "nothing" counts as a difference where columns exist.*

**Computes.** Names only. The list of files is read once for each object (:962).

**Why.** Both functions go through the members of the same file and split the names in the same way (`_harmonic`). ∎

**Used by.** `cells/leaf_setup.py:308`.

**Open.** Nothing.

## `Data.hold` (lines 980-989)

Exact. For one cell the arrays under their modes, for the three kinds b, Xb, Xc, or "nothing" if no file has the name of the cell. Another kind, or two members with the same kind and mode, is refused (*test* :987); only if the archive has the very same name twice, the last one counts here, and `Data.hold_index` stops. The arrays are unchanged. Format, shape and finiteness are not tested here (*finite: `checks/side_conditions.py:187-199`; bits: `holds/columns.py:34-45`*). For a file with a wrong name see `Data.hold_index`. **Used by.** `cells/leaf_setup.py:296`, `checks/side_conditions.py:191`, `checks/clauses.py:746`, `assembly/skeleton_data.py:317`, `holds/stage.py:39, 52`, `models/stage.py:94`, `data/checks_stage.py:36`. **Open.** Nothing.

## `Data.hold_count` (lines 991-1007)

Exact. The number of holds in the file of a cell: the first length of every array of the file; all are equal (*test* :1006). It is 0 if no file has the name of the cell. Only the headers are read. An array without a length, or a file without arrays, stops the call. **Used by.** `cells/leaf_setup.py:300, 313`, `checks/free_count.py:121`. **Open.** Nothing.

## `Data.port_folders` (lines 1009-1021)

Exact. It returns the names 000, 001, … without a gap; their number is the sum of the numbers in the options of the runs of blocks, each a whole number ≥ 0, and each name is a folder (*tests* :1013, 1017, 1019). **Used by.** `cells/leaf_setup.py:396`, `checks/free_count.py:100`, `assembly/skeleton_data.py:360`, `data/checks_stage.py:10`. **Open.** Nothing.

## `Data.port_cells` (lines 1023-1038)

Exact. It returns the sorted list of the cells that have a file in a folder. Each file name is the name of its cell in the one normal way of writing, so no cell occurs twice (*test* :726); each is a cell of the mesh (*test* :1037); all folders together have 75799 files (*test* :1029). The listings are read once for each object. A folder that does not exist stops the call. **Used by.** `cells/leaf_setup.py:292`, `checks/free_count.py:101`, `assembly/skeleton_data.py:361`, `data/checks_stage.py:39`. **Open.** Nothing.

## `Data.port_index` (lines 1040-1052)

Exact. For one folder and one cell it gives the names of the ports (*test* :1051 that they are there) and, for each kind w, u and each mode (n,l), the list of positions. *Assumption:* the file exists; otherwise Python stops. *Callers ask `Data.port_cells` first.* **Names and positions are the same as in `Data.port`**, since both take them from the same members of the same file in the same way. It passes over unknown members; since `Data.port` runs on every file in the stage "data_checks" (`data/checks_stage.py:43`), there are none. That the names are different is not tested here (*tests `cells/columns.py:69`, `checks/free_count.py:104`*). **Used by.** `cells/columns.py:169`, `cells/leaf_setup.py:354`, `checks/free_count.py:102`, `assembly/skeleton_data.py:325`. **Open.** Nothing.

## `Data.port` (lines 1054-1078)

**Assumes.** The file exists (otherwise Python stops). *Callers ask `Data.port_cells` first.*

**Concludes.** One output for one folder and one cell: the names of the ports, and for each kind w, u and each mode (n,l) the matrix and its positions. If the call returns:
1. Names and positions are those of `Data.port_index`.
2. Each matrix has positions and each list of positions a matrix (*test* :1065); the file has no other kind of member (*test* :1063). Two spellings of one member are not refused, as in `Data.model`; the later one counts.
3. For each mode (n,0) with n ≠ 0 the mode (−n,0) is there, with the same positions, and the matrices are exactly conjugate (*test* :1073-1077; "not a number" fails). So block 0 is a real field. For n = 0 nothing is tested here; `cells/columns.py:87-93` tests it.

**Not concluded.** That the names are different (*tests as for `Data.port_index`*); that a matrix has as many columns as positions (*test `cells/columns.py:81`*); finite entries and number format (*`data/checks_stage.py:46-48` tests every matrix of every file*).

**Computes.** Texts and copies.

**Why.** These are the tests. ∎

**Used by.** `cells/leaf_setup.py:340`, `data/checks_stage.py:43`.

**Open.** Nothing.

## `Data.forcing_modes` (lines 1080-1086)

Exact. The list of the modes (n,l) of the spline data of the holds, as pairs of whole numbers; the array has two columns and a whole-number format (*test* :1084). Repetitions are not tested. **Used by.** `checks/clauses.py:429, 899`, `weights/stage.py:26`. **Open.** Nothing.

## `Data.weight_functions` (lines 1111-1126)

Exact. The table of the weight functions, decoded. Each list under one of the names C, KT, KX, ZT, ZX, c consists of doubles (*test* :1117; whole numbers and texts are refused), is a full rectangle (otherwise NumPy stops), and becomes an array with 64 bits without loss. "Not a number" and infinity pass here; *finite: `weights/tail.py:101` and `weights/functions.py`*. **Used by.** `bounds/stage.py:59`, `checks/side_conditions.py:562, 653`, `checks/clauses.py:429, 630, 859, 863, 870`, `checks/data_conditions.py:1717, 1864`, `weights/stage.py:26`. **Open.** Nothing.

## `Data._parameters` (lines 1128-1183)

**Assumes.** Nothing.

**Concludes.** One output, the table `params` of all numbers of the theorem, made when the data are opened (:759). If it returns:
1. *Exact fractions:* d_a, λ̄, λ̄⁰, U, the couplings, κ_b, the constants of the theorem (:1136-1139), the rows τ_l and τ^π_l, the radii, ρ, s, `kappa_bound_adjoint`, ε_s, Ω₋, Ω₊. `c_pins` has the nearest doubles of the couplings.
2. k and s agree in the two files that hold them (*tests* :1140, 1151). Radii, s and ρ have k entries, and the lists J_a and J_s (counted from 0) split 0, …, k−1 (*test* :1159).
3. The breaks in t and in x are finite doubles and increase strictly from 0 to 1 (*test* :1168-1170).
4. 0 < Ω₋ ≤ Ω₊ (*test* :1172).
5. If m is a whole number: a₋ = Ω₋/m and a₊ = Ω₊/m exactly.
6. The names listed in 1 to 5 have the values described there, and the file of the stage parameters replaces none of them (*test* :1180). A further entry in the list of the theorem cannot replace a number set before it (*test* :1146). If it has the name of a number set after it (:1152-1177), such as `s` or `radius`, it is replaced without a message; the value described here stays. If the file of the stage parameters is missing, its names are missing and no message comes here; `checks/clauses.py:792` then stops.

**Not concluded.** The types of m and of l_* and the signs of the constants. *m = 19 is tested as a value at `checks/clauses.py:344-349`.* If m were stored as the double 19.0, a₋ and a₊ would be rounded doubles; the clause at `checks/clauses.py:850-851` tests the enclosure for the numbers that are used, so this would do no harm. *l_* = number of rows τ_l less 1: test `final.py:216`.*

**Computes.** Exact fractions; `c_pins` as in `orbit_parameters`.

**Why.** These are the tests, and exact arithmetic of Python's fractions (*specification*). ∎

**Used by.** Every stage, as `ctx.params`, and :788, 847.

**Open.** Nothing.

## Other functions

| function | lines | class | what it does |
|---|---|---|---|
| `_plain` | 79-83 | glue | stops if a name is empty, hidden or holds a path |
| `_visible` | 86-88 | glue | the names in a folder that do not begin with a point |
| `_json` | 96-100 | glue | reads a JSON file and notes it by `_opened` |
| `field_constants` | 208-210 | glue | R_m as a double and the list of fields without a radius R_m; `holds/enclosures.py:107`, `data/format.py` |
| `_within` | 246-247 | part of `close`, `full_domain`, `potentials` | are all numbers between 0 and size−1? True for an empty list |
| `_Family.__init__` | 271-274 | glue | an empty family with its signature |
| `_coo` | 464-466 | part of `full_domain` | sorts entries by row, then column |
| `full_domain.reflected` | 507-510 | part of `full_domain` | sign times value or conjugate, exact |
| `dense_block` | 551-560 | exact | a rectangle of the coefficients of one term as a full matrix, 0 where none is stored; right because no place occurs twice; `data/format.py:82` |
| `_jets_at_one` | 577-584 | part of `potentials` | the number v₁ of item 5 |
| `potentials.family` | 603-605 | part of `potentials` | finds or makes the family of a signature |
| `_npz` | 706-708 | glue | all arrays of a file, unchanged; stored Python objects are refused |
| `_harmonic` | 711-714 | glue | splits a member name into kind and (n,l) |
| `cell_name` | 717-718 | glue | the text "level_i_j" of a cell |
| `_port_file_cell` | 721-728 | part of `port_cells` | the cell of a file name; only the normal way of writing passes |
| `_port_ids` | 731-734 | part of `port`, `port_index` | names of ports as tuples; parts that are whole numbers become numbers |
| `_leaves`, `_exact` | 737-742, 745-748 | glue | the entries of nested lists; the same lists as exact fractions |
| `Data.__init__` | 754-759 | glue | stores the folder and makes `params` |
| `Data._path`, `_hold_path` | 761-762, 958-959 | glue | paths |
| `Data.bubble_constants` | 783-785 | glue | doubles under whole numbers; names that are not whole numbers are passed over; `checks/clauses.py:876` |
| `Data.field_index`, `field_constants`, `field_entries`, `half_domain`, `full_domain`, `potentials` | 800-801, 803-804, 806-807, 809-810, 812-813, 815-816 | glue | call the functions above with the data folder |
| `Data._count_json`, `_count_npz` | 820-821, 823-824 | glue | a file of the folder `count`, decoded, or its arrays; noted by `_opened` |
| `Data.block_runs` | 921-923 | glue | first and last block of each run; `checks/mode_rule_stage.py:20`, `checks/side_conditions.py:387`, `checks/clauses.py:841` |
| `Data.join_options` | 932-933 | glue | the options of block 0; `checks/free_count_stage.py:15` |
| `Data._hold_listed` | 961-966 | part of `hold` | is there a file for the cell? Tests the number of files |
| `Data.hold_splines` | 1088-1089 | glue | the arrays of the spline data of the holds, untested; `holds/stage.py:25`, `checks/data_conditions.py:78, 117, 293, 360, 403` |
| `Data.plane_credit` | 1091-1092 | never called | the arrays of the plane credit |
| `Data.plane_credit_spec` | 1094-1097 | glue | the description in that file; `plane/patches_stage.py:77, 82, 103` |
| `Data.plane_credit_rows`, `booking_rectangles` | 1099-1100, 1102-1103 | glue | called only by `data/checks_stage.py:28-29`, which shows that the files can be read |
| `Data.stage_parameters`, `final_parameters` | 1105-1106, 1108-1109 | glue | decoded files; `checks/side_conditions.py:531, 626`, `checks/clauses.py:504, 792`, `exterior/stage.py:26` |
| `Data.weight_functions.arrays_of` | 1112-1125 | part of `weight_functions` | the walk through the table |
| `open_data` | 1186-1188 | glue | stops if the folder `orbit` is missing, then opens the data |
