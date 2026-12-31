# holds/columns.py

The count uses 2k vector fields given as splines: k forces (family b) and k generators (family X). For each cell K the data contain files with their Legendre coefficients in 32-bit numbers, the *stored columns*.
This file computes the coefficients again in doubles, rounds them to 32 bits and demands that the stored columns are the same, bit for bit.
It returns one number for each kind of column that bounds the distance between the stored field and the exact spline field.
It runs once, in the unit "columns" of the stage `holds` (`holds/stage.py:34-41`). The number for the gradients of the generators is `round_Xh`; it goes through `holds/merge.py:123-124` into the last inequality (`final.py:480-493`). The other two are only recorded.

**Notation.** u = 2⁻⁵³. `:25` is a line of the file named last before it, or of this file. "Stops" means: an error ends the unit, and there is no result. Nothing in `holds/` catches it. The kinds of supplier are those of `Common/Words.md`, section 4; a data check in `checks/` or `assembly/` is a *later test* there. L7, L10, N9, N13 and N18 are entries of `Common/Assumptions.md`, section 8.
- K = [r₁,r₂]×[z₁,z₂] is a cell, J(K) its bound for |n|. H is the side of the root square, R_d the radius of the spline tree.
- The three *names*: b (values of the forces, 3 components), Xb (gradients of the forces, 9), Xc (gradients of the generators, 9). A *mode* is a pair (n,l).
- C are the exact coefficients of the spline field on K in orthonormal Legendre polynomials, Ĉ the doubles that `HoldSplines.columns` gives for them, C′ the numbers Ĉ rounded to 32-bit numbers (real and imaginary part apart). Λ ≥ 1 is the largest entry of the exact tables behind Ĉ; see `holds/splines.py`.
- μ_K(V) = (4π r₂ Σ|V|²)^(1/2), the sum over all entries (hold, component, two degrees) of all modes, both signs of a mode included. For a field F on K with coefficients V one has 4π Σ ∫_K r|F|² dr dz ≤ μ_K(V)². The factor 4π is 2π for the angle and 2 for the halves z > 0 and z < 0.

## `exact_columns` (lines 12-31)

**Assumes.**
- `splines` has passed `check_traces` and `check_structure`. *Caller: `holds/stage.py:37`, before the only use at :39.*
- `box` is a dyadic square; if it meets the inside of the spline tree, it lies in one tree square. *Test: `holds/splines.py:396-407`, in fractions; otherwise it stops.*
- For each name, with Ĉ and e = `err2` as `HoldSplines.columns` returns them: if they are finite, μ_K(Ĉ−C) ≤ 0.97·√e + 10⁻²⁶⁶·Λ + 10⁻¹⁵⁰. *Contract of `holds/splines.py:380-456`, for cells of side h ≥ 2⁻¹⁰⁰⁰ (this data has h ≥ 5/4, test `defect/projected.py:423`).* A mode without entry has C = 0. The entry of (−n,−l) is the conjugate of the entry of (n,l), and both are there or none. *The same contract.*
- No array of a mode is empty (there is at least one hold). *No line tests it.*
- For conclusion 1: every tree square is a union of cells. *Caller: `rounding_of_columns`, conclusion 1, tested at :65-66 before the first call.* Without it a cell larger than a tree square could have its centre outside the tree and still meet it.
- Λ ≤ 10²³³. *No line tests it, because no line limits the table of bubbles (page of `holds/splines.py`). For this data it is true (`LIMITS.md`, row 29).*
- r₂ ≤ 2000. *Data check: `checks/data_conditions.py:333`, for all cells whose near corner is within the radius.*
- The arrays of one name have together N ≤ 2⁴⁰ entries. *Memory: they are held at the same time, 16 bytes each; 2⁴⁰ of them are 17.6 terabytes.*
- The modulus that NumPy gives for a complex double has a relative error ≤ 4·10⁻⁴ if it is ≥ 2⁻¹⁰²². *Specification: L7; source of NumPy 2.5.5 (≤ 3.25u in the normal range).* For smaller numbers nothing is needed, because their squares vanish.
- The conversion to a 32-bit number is rounding to nearest. *Specification: IEEE 754; for NumPy N13; source of NumPy 2.5.5.*

**Concludes.** Outputs: `None`, or a pair (stored, e′). The caches of `splines` may grow; nothing else is changed. The dictionary that `columns` returned is changed, but nobody else holds it.
1. *`None`:* max(r₁,z₁) ≥ R_d, or the centre of K lies in no tree square, or neither b nor Xc has a mode with l ≥ 0. In all three cases the exact fields of both families are 0 on K. (For the first two see `HoldSplines.columns`. For the third: a mode without entry is 0; the modes of Xb are those of b; if the gradients Xc vanish on K, then so does the generator, because `columns` leaves out a mode of family X only if all its coefficients that matter on K are 0.)
2. *stored:* for each name the arrays C′ of the modes with l ≥ 0, contiguous. Every mode of every name has |n| ≤ J(K), test :24. The array of (0,0) is real, test :28.
3. *e′:* for each name a double. If it is finite, then in exact numbers √e′·(1+8u) ≥ √e + 2⁻²⁴·μ_K(Ĉ) + 0.99·10⁻³⁰, and so

   √e′·(1+8u) ≥ μ_K(C′−C) + 0.98·10⁻³⁰, provided all C′ are finite.
4. *Not finite:* if an entry of Ĉ is infinite or NaN, or a square overflows, e′ is infinite or NaN, or there is no result: :28 stops, or Python raises its overflow error, because the last square in :27 is a square of a Python number. Then nothing is claimed. The value reaches `holds/merge.py:140, 145, 146`, where the conversion stops. If only the rounding to 32 bits overflows, C′ has an infinite entry. Then the stored file has it too, and the clause `holdColumns` fails (`checks/side_conditions.py:599-600`).

**Computes.** For each name E = Σ|Ĉ|² over all entries and both signs, and e′ = (√e + 2⁻²⁴·√(E·4π·r₂·1.001) + 10⁻³⁰)².

**Why.** Rounding to nearest gives |C′−Ĉ| ≤ 2⁻²⁴|Ĉ| for each part, or ≤ 2⁻¹⁵⁰ if the part is below 2⁻¹²⁶. The second kind adds at most (8π r₂N)^(1/2)·2⁻¹⁵⁰ < 2·10⁻³⁷. The factor 1.001 pays N·u ≤ 1.3·10⁻⁴ for the sum in any order, twice the error of the modulus, and a few products. Squares that vanish cost less than 10⁻¹⁵⁰. With Λ ≤ 10²³³ all absolute losses together are below 10⁻³².

**Used by.** `_one_cell` (:53), only.

**In Lean.** `exact_columns.contract` (`columns.lean`) has conclusion 3, for one name: lines 25-27 and the conversion to 32-bit numbers. It assumes: no empty array, at most 2⁴⁰ entries, e is ≥ 0, +∞ or not a number, 0 ≤ r₂ ≤ 2000, 1 ≤ Λ ≤ 10²³³, and the bound of μ_K(Ĉ−C) above as the hypothesis `splines_error`. This bound is conclusion 3 of `HoldSplines.columns`, which has a Lean theorem, but no Lean lemma connects the two: that theorem counts a mode and its negative by a weight 1 or 2, this one lists both, and its own assumptions (h ≥ 2⁻¹⁰⁰⁰ among them) are not carried along. The bound Λ ≤ 10²³³ is tested by no line. Not in Lean: conclusions 1 and 2, the tests of lines 24 and 28, and the choice of the modes with l ≥ 0. `exact_columns.exists_result` shows that the Lean function has a result.

**Open.**
- **[warning]** Λ ≤ 10²³³: see `HoldSplines.columns` on the page of `holds/splines.py`. It is the same limit, not a new one. This data keeps it (`LIMITS.md`, row 29).

## `same_columns` (lines 34-45)

**Assumes.**
- `mine` is `None` or has the three names, each with contiguous arrays. *Caller: :54-55, from `exact_columns`.*
- `given` is `None` or a table of the same form. *Caller: :55; it comes from `data/read.py:980-989`, which gives `None` exactly if no file is listed for the cell.*

**Concludes.** One output, true or false; nothing is changed. It is true exactly if
- both are `None`; or
- none is `None`, and for each of the names b, Xb, Xc the sets of modes are equal, and for each mode the two arrays have the same type of numbers, the same shape and the same bits.

If only one is `None`, it is false. A name that is missing in `given` counts as a name without modes. A name in `given` other than the three is not looked at here; the reader refuses it, *test `data/read.py:987`*.

**Computes.** The bits are compared as whole numbers of 32 bits. So −0 and 0 differ. Two NaN with the same bits are equal; the clause `holdColumns` (`checks/side_conditions.py:187-199, 599-600`) excludes them. If a stored array does not lie in one piece in memory along its last axis, NumPy stops with an error.

**Why.** Line by line from the source.

**Used by.** `_one_cell` (:55), only.

**Open.** Nothing.

## `rounding_of_columns` (lines 58-79)

**Assumes.**
- `splines` as in `exact_columns`. *Caller: `holds/stage.py:37`.*
- `cells` gives all cells of the count, with their boxes in doubles and J(K). *Caller: `holds/stage.py:39` with :29 and :33.*
- The cells are different dyadic squares that do not overlap and fill the root square; `box` is exactly the square of the name. *Data check: `assembly/skeleton.py:149-164` and `assembly/index_checks.py:228-241`.*
- `read_columns`(K) gives the content of the stored file of K, or `None` if none is listed. *Contract of `data/read.py:980-989`.*
- `square_at` gives the tree square of a point, or a negative number if there is none. *Page of `holds/splines.py`.*
- At most 8000 cells have columns. *Data check: `checks/data_conditions.py:335`: it counts all cells whose near corner is within a radius ≥ R_d.*
- The file that `read_columns` opens here has the same content as the one that the leaves open later. *Taken for granted ([glue]: `Common/Assumptions.md`, section 8, N27; for a change that is taken back N9).* Meant as supplier is the test "no data file was read with two contents" (`final.py:322-323`), but it does not see this reading. The files are opened in the four child processes (:55, :70-71; `holds/stage.py:39`). The set of opened files (`data/read.py:76, 91-93`) grows only in the children, and nobody hands it back; `cells/columns.py:166-188` does so in the same situation. The list of the unit is made in the parent (`driver/worker.py:302-307, 381`). So the names are missing in every run.
  - *Example:* a hold file has the content that this file computes while the unit "columns" runs, and another content before and after. Then all tests pass, but conclusion 2 is false for the file that the leaves read.
  - It does harm only if a file is changed during the run and changed back. The stage `data_hash` compares all files with the list of checksums before any other unit starts (`driver/worker.py:371-373`), and the units that read hold files in their own process list them with the same checksum (`final.py:340-343`). The checksums of all data files after the run would settle it, here and for the stages leaves, input_checks and assembly (`_opened`, page `data/read.md`).
- Python's sum of n numbers ≥ 0 has a relative error ≤ (n+10)u. *Specification: L10; documents and source of Python 3.13.* The power ½ errs by at most 1 ulp. *Specification: `Common/Assumptions.md`, section 5, C library.*
- A child process sees the values that the parent had when it was started, and an error in a child stops the parent. *Specification: N18; for the errors in `map` (:70-71) the source of Python 3.13.5 ([places](../Common/Sources.md#n18)).*

**Concludes.** One output: for each name a double ρ. The global table of this file is filled and emptied again; if an error occurs in between it stays filled, but then the unit has no result. If the function returns, then:
1. *The tree is covered.* Each tree square is the union of cells. So every other cell meets the tree at most in its boundary, and the exact fields are 0 there. `HoldSplines.columns` needs this for its conclusion 1.
2. *The files are right.* For each cell of the count: there is no file, and the exact fields are 0 on K; or the file contains exactly the arrays C′ of the modes with l ≥ 0, and all its modes have |n| ≤ J(K).
3. *The bound.* If ρ is finite and all C′ are finite, then ρ ≥ (1+9·10⁻¹⁰)·(Σ_K (μ_K(C′−C) + 0.98·10⁻³⁰)²)^(1/2), the sum over the cells that have columns. So ρ ≥ (1+9·10⁻¹⁰)·((Σ_K μ_K(C′−C)²)^(1/2) + 0.98·10⁻³⁰) if at least one cell has columns. The factor is needed: `merge_parts` turns ρ into a decimal text, which can be smaller by uρ, and that can be far more than 10⁻³⁰.

In words: let X_h be the exact spline field of generator h, Γ_h the matrix field with the stored coefficients Xc, and N the L² norm over the whole space. Then (Σ_h N(Γ_h−∇X_h)²)^(1/2) ≤ ρ, and so N(Σ c_h(Γ_h−∇X_h)) ≤ |c|·ρ for each real vector c. The same holds for b (values) and Xb (gradients) of the forces. Each kind is rounded by itself, so a stored gradient is close to a gradient but is not exactly the gradient of any field. The surplus 0.98·10⁻³⁰ in the number for Xc is needed by `merge_parts`, see there.

An infinite ρ or a NaN claims nothing; it stops the merge at `holds/merge.py:140, 145, 146`. The way through `holds/stage.py:40, 60` as hexadecimal text changes no bit.

**Computes.**
- The cells with max(r₁,z₁) < R_d whose centre lies in a tree square. Their areas, added as fractions, must equal Σ (H/2^λ)² over the tree squares, λ the level (:65-66).
- `exact_columns` and `same_columns` for each cell, in four processes or in one. Both ways give the same list. No cell may differ (:75-77).
- ρ = (Σ_K e′_K)^(1/2)·(1+10⁻⁹).

**Why.** *Covering:* each counted cell lies in the tree square that contains its centre, *test `holds/splines.py:399-407`*, which runs for each of them at :53. The cells do not overlap, so equal areas mean that they fill the tree. *Bound:* 10⁻⁹ is 9·10⁶u. The sum over at most 8000 cells, the factor 1+8u of `exact_columns` and the root use less than 10⁴u of it, so more than 9·10⁻¹⁰ is left. The last step of 3 is Σx_K ≥ (Σx_K²)^(1/2) for x_K ≥ 0.

**Used by.** `holds/stage.py:39`, only, with four processes.

**In Lean.** `rounding_of_columns.contract` (`columns.lean`) has conclusion 3, for one name: line 79. It assumes at most 8000 cells with columns (the data check above), that each e′ is ≥ 0, +∞ or not a number (`exact_columns.contract` gives this), and, for each cell with a finite e′, the inequality of conclusion 3 of `exact_columns`; no Lean lemma passes it from the one theorem to the other. Not in Lean: conclusions 1 and 2 (the tiling test, the comparison of the files, the fields that are 0 on the other cells). `rounding_of_columns.exists_result` shows that the Lean function has a result.

**Open.** Nothing.

## Other functions

| function | lines | kind | what |
|---|---|---|---|
| `_one_cell` | 51-55 | part of `rounding_of_columns` | runs `exact_columns` and `same_columns` for one cell, with the splines and the reader from the global table; gives the cell, e′ or `None`, and the result of the comparison |
