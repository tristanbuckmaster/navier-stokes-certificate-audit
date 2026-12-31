# plane/patches_stage.py

The stage `plane_patches`. A *patch* is a rectangle [ρ₁, ρ₂] × [0, H] at the plane z = 0, with a mode number n < 0, a block l and charges b. For each patch the stage forms two matrices (`credit_matrices.py`) and tests them twice (`check_bernstein.py`, `check_dual.py`).
This file puts the two tests before the right matrices with the right geometry. That is what it must conclude.
Results: `credits`, and the summary with patches and segments. They are read by `assembly/final_system.py:626-629`, `count/assembly.py:129, 138-140`.
Read a second time on 29 December 2026: every section against the source, the short proofs done again, the suppliers at their lines. The contracts of the two functions `check_patch` were read, not proved again. No program was run and no data file was opened.

**Units of length.** The finest cells have the side g = H₀/2^Lmax. H₀ is a double, and dividing it by a power of two is exact as long as the result is not below 2⁻¹⁰²² (H₀ = 40960 by the later test `checks/side_conditions.py:672-674`; for Lmax ≥ 1024 the division stops with an error). So g is without error.

**The products a·g are exact in a run that ends with PASS.** Let a be a whole number of `seg`. By conclusion 3 of `test_dual`, a·g is exactly the side of a cell, so it is a double. Let a ≠ 0. A double is an odd whole number below 2⁵³ times a power of two. For a·g this odd number is the odd part of a times that of H₀, so the odd part of a is below 2⁵³. So a is a double too, and the rounded product is a·g itself. No limit for Lmax is needed.

## `layers_of` (lines 17-19)

Exact. One list of layers for each segment. A single number b becomes one layer [0, H] with charge b; a list stays as it is. That the layers fill [0, H] without gap is not tested here. *Tests: `plane/check_bernstein.py:65-71`, `plane/check_dual.py:109-114`; also `check_layers` in `plane/credit_matrices.py`.* **Used by.** Lines 31 and 46; `test_dual` makes its layers itself (:68-69), in the same way. **Open.** Nothing.

## `patch_form` (lines 22-32)

A proposal, with one property that is used. It returns the segments in units of g as whole numbers, the two matrices and a number `eps`. The segments are rounded to the nearest whole number (:30). That they are the true sides is tested at :65-66. The matrices are judged by the two tests. `eps` is recorded only (searched: no line reads it). On the way 0 < |n| ≤ J is tested for each of the cells (`plane/credit_matrices.py:54`). *Used:* the matrices have one block for each segment, in the order of the segments. **Open.** Nothing.

## `test_bernstein` (lines 35-46)

**Assumes.**
- The products `seg`·g are exact. *Later test in the same unit: `test_dual` at :94, whose verdict is demanded at :96; see "Units of length". No circle: `test_dual` does not use this function.*
- The numbers of the box and H₀ are doubles, or whole numbers below 2⁵³. *Data: `data/read.py:826-836, 1094-1097`. NaN and ±∞ stop `exact` with an error.*

**Concludes.** Output: the pair that `check_bernstein.check_patch` returns, verdict first. Nothing is changed. If the call returns, then `check_patch` was called with
- the segments as exact fractions a·g, the first beginning at ρ₁ > 0 and the last ending at ρ₂, as exact numbers (:42);
- as many charges as segments, and 0 < H ≤ H₀ (:44);
- one list of layers for each segment, H, the number k = |n|·m, the degree q, and the two matrices as given.

That neighbouring segments fit together is not tested here. *`check_patch` tests it itself (`plane/check_bernstein.py:55-56`).*

**Computes.** The products a·g, exact.

**Used by.** Line 93; `Audit/plane/check_bernstein.md`, as caller.

**Open.** Nothing.

## `test_dual` (lines 49-70)

**Assumes.**
- `cells` is the list of boxes and numbers J of all cells of the count. *Caller: `_inputs`, :75-77.*
- Each cell has r₁ < r₂. *Data check: `cells/skeleton.py:28-30`.* It is used only for the last sentence under "Why".
- m > 0. *Data; the sign of n is also demanded later, `assembly/index_checks.py:1495-1496` and `assembly/final_map.py:358`.*

**Concludes.** Output: the pair that `check_dual.check_patch` returns, verdict first. Nothing is changed. If the call returns, then, all in fractions and without rounding:
1. The segments are the sides on z = 0 of **all** cells of the mesh that touch the plane and lie between ρ₁ and ρ₂, from left to right.
2. The first begins at ρ₁ > 0, the last ends at ρ₂, and each begins where the one before ends (:60-63).
3. The stored whole numbers `seg` are exactly these sides, divided by g (:65).
4. 0 < H ≤ H₀, and k = −n·m > 0, so n < 0 and k is the same number as in `test_bernstein`.
5. There is one entry of charges for each segment (:67). `check_patch` gets the layers as fractions of the stored doubles, and the two matrices as given.

**Computes.** Differences and quotients of fractions, exact.

**Why.** Read off from the lines. Fractions of doubles are exact, and NaN or ±∞ stops with an error. A whole number of `seg` equals a fraction at :65 only if both are the same number. No two cells give the same side [a, b]: they would stand next to each other in the sorted list, and :62 would ask b = a.

**Used by.** Line 94; `Audit/plane/check_dual.md`, as caller.

**Open.** Nothing.

## `run` (lines 85-98)

**Assumes.** The two functions `check_patch` keep their contracts (`Audit/plane/check_bernstein.md`, `Audit/plane/check_dual.md`).

**Concludes.** No return value. If the call ends, then for the patch i in the name of the unit:
1. **Both verdicts are true** (:95-96), and only then the matrices are stored.
2. Both tests had the same matrices, and these are the stored ones, bit for bit. Both had the same segments, the same layers, the same k, q and H: `test_bernstein` as a·g, `test_dual` as sides of cells, which are equal by its conclusion 3.
3. The summary holds the patch as it stands in the data; doubles are written as texts (`Audit/driver/store.md`, `encode`).

**Computes.** Nothing.

**Why.** Read off from the lines. For 2: `seg`, `upper`, `lower` are not changed between :92 and :97, as neither test writes into its arguments *(see the two pages)*.

**Used by.** `merge`; `Audit/assembly/final_map.md` and `Audit/assembly/index_checks.md`, as supplier of tested credits.

**Open.** Nothing.

## `merge` (lines 101-116)

**Assumes.** The list of patches is the same as when the units ran. *Later test: all units and merges read data files with one content, `final.py:283-323`.*

**Concludes.** Output: a summary with the list of patches, the segments, the summaries of the units, all **in the order of the data**. Stored: the file `credits` with `seg_i`, `H_i`, `Lo_i` for each patch i, bit for bit, and the numbers n and l of the patches in the same order (whole numbers: *later test `assembly/index_checks.py:1495`*; a number that is not whole would lose its fraction at `assembly/final_system.py:628`). So the index i means the same patch everywhere. There is at least one patch (:104).

**Computes.** Nothing.

**Used by.** `assembly/final_system.py:626-629`, then `assembly/final_map.py:352-367`, which tests the form of the matrices again; `count/assembly.py:138-140`; `assembly/index_checks.py:1443-1543`, which tests segments and charges again.

**Open.** Nothing.

## Other functions

| function | lines | what it is |
|---|---|---|
| `_inputs` | 73-77 | glue: patches, boxes, J, H₀, Lmax, q, m from the data |
| `units` | 80-82 | glue: one unit for each patch |
