# arith/range_monitor_torch.py

A double loses digits if its modulus is below 2⁻¹⁰²². The bounds for relative errors on the other pages are then wrong. This file looks for such losses while three stages of the program run: `bounds_second_model`, `cell_models` and `holds`. It computes no bound. It counts **events**. An event says: a result has modulus below 2⁻¹⁰⁰⁰ although the exact value is not 0, or something happened that the file cannot judge. There are two kinds of watch. The **watcher** sees each PyTorch operation while it is switched on. The **number tests** stand in the text of five modules, which is rewritten before it runs: `holds/fields.py`, `holds/covers.py`, `holds/enclosures.py`, `models/cell_models.py`, `bounds/second_model_suprema.py`; they are never off. The number of events goes to the results of the stages. These demand that it is 0: `bounds/second_model_suprema.py:840`, `models/stage.py:201`, `holds/merge.py:155` with `holds/stage.py:74`, and `final.py:241`. **No event says nothing about infinity and "not a number" (NaN), and nothing about work done while the watcher is off.**
**State.** Every contract has its proof. One fact without a document is a standing assumption, supported by trials: that cuBLAS uses no method of Strassen's kind inside a matrix product (`__torch_dispatch__`; P4). For the numbers of cuBLAS the pages of the stages `bounds_second_model`, `cell_models` and `holds`, and the Lean theorems that there are for these lines, take the error bound from the statement (B) instead (`Audit/Common/Assumptions.md`, section 5, row "Matrix products": for the certified run checked for every number of these products (`checks/cublas/`: script, proof by hand, result: passed); for another run assumed, supported by trials (P4)); there this monitor supplies only the fact on tiny products.

**Notation.** A line number without a file belongs to the file named last before it in the same item, or else to this file. u = 2⁻⁵³. RN is rounding to nearest. X is the exact value of one operation, applied to the numbers that are held; X′ is the held result. A *part* is a real number, or the real or the imaginary part of a complex number. "Array" means a PyTorch array unless NumPy is named.

## `_is_float_tensor` (lines 114-115)

Exact, no assumption. The answer is yes if the argument is a PyTorch array of real or complex floating-point numbers, of any length (also 32 bits). For all other values, also for arrays of whole numbers or truth values, it is no. Used at :123, :404 and :437.

## `smallest_nonzero` (lines 130-138)

**Assumes.**
- v is an array of real or complex numbers. *Caller: :385 (both factors of a matrix product), :498 (`need`). Line :522 stands in a function that nobody calls.*
- Modulus, comparison with 0 and minimum are exact, also for numbers below 2⁻¹⁰²². *Specification: IEEE 754, PyTorch. In addition a test on each card before each unit, `arith/float_checks.py:175-176`, required at `driver/worker.py:260-261`: a pass says that 2⁻¹⁰³² is not read as 0 in a product.*

**Concludes.** One output, a single double s on the card of v. Nothing is changed.
- s = the smallest |p| over all parts p of entries of v with p ≠ 0 and p not NaN. If there is no such part, also for an empty array, s = +∞.
- So each part p of v is 0, or NaN, or |p| ≥ s.
- s is never 0 and never NaN. **A NaN in v is passed over in silence.** An infinite part counts as +∞.

For a complex array these are the parts, not the moduli of the entries.

**Computes.** Exactly the minimum above. There is no rounding. A 32-bit number becomes a double without error.

**Why.** A comparison p > 0 is false for p = 0 and for NaN. In both cases |p| is replaced by +∞ before the minimum is taken. All other |p| stay as they are.

**Used by.** :385, :498.

**Open.** Nothing.

## `_flush` (lines 152-157)

**Assumes.**
- The marks that wait under one name lie on one card. *Caller: `_note` puts the card into the name (:162).*
- The watcher is off or set aside, so the additions made here are not counted. *Caller: :165, reached from the watcher itself, from `need` (inside `free()`, :497) and from `disc` (test :509); and :596, inside `free()`.*

**Concludes.** No returned value. Changed: the table of sums, the list of waiting marks, its length. For each name the sum grows by the number of true marks that waited under it. Afterwards no mark waits. So no mark is lost.

**Computes.** Sums of truth values as 64-bit whole numbers. Without error: a sum of more than 2⁶³ marks would need more than 2⁵¹ calls, because at most 4096 marks wait (:42, :164).

**Why.** Each waiting mark is added once and then removed from the list.

**Used by.** :165, :596.

**Open.** Nothing.

## `_note` (lines 160-165)

**Assumes.** The mark is one truth value on a card. *Caller: :386, :394, :440, :498, :512, :514. Each forms it by a comparison of a single number or by "is it true for some entry".*

**Concludes.** No returned value. The mark now waits under the given name and the name of its card. When 4096 marks wait, `_flush` is called. Nothing is read back from the card here, so a mark counts only when `report` is called.

**Why.** The mark is put at the end of a list. All work of the three stages runs on the one standard stream of a card, in order: a search for `Stream(` in `bounds/`, `models/`, `holds/`, `data/` and `arith/` finds nothing. So the mark is complete before it is added.

**Used by.** The six lines above.

**Open.** Nothing.

## `host_event` (lines 168-170)

Exact, no assumption. It adds 1 to the count under the given name (kind, file, line). It returns nothing. Such an event is never taken back; only `report` reads and clears the counts. Used at :184, :204, :207, :227, :252, :392, :400, :406, :430, :439 and :507. The place comes from `_site` (:141-149) and serves only the reader of the report: if two events get the same name, both are counted.

## `_check_scalar_factor` (lines 180-184)

**Assumes.** x is a number of Python or NumPy, not an array. *Caller: :209-212 and :432-434 test the type.* The limits are 2⁻⁵⁰⁰ and 2⁵⁰⁰ (:40). They are never changed.

**Concludes.** No returned value. If no event is counted, then 2⁻⁵⁰⁰ ≤ |x| ≤ 2⁵⁰⁰, or x = 0 and 0 is allowed. NaN and ±∞ give an event. 0 is allowed for a factor and for a numerator (:210, :212), not for a divisor. In a quotient seen by the watcher a numerator 0 gives an event, too (:434); this is only stricter.

What the callers use: a card may compute x/c, for an array x and a number c, as RN(x·RN(1/c)) (two roundings; *specification: `Audit/Common/Assumptions.md`, section 5*). With no event, 1/c lies in [2⁻⁵⁰⁰, 2⁵⁰⁰], so RN(1/c) has a relative error ≤ u. If the result is watched, x/c then has a relative error ≤ 2u+u².

**Computes.** Two comparisons, exact, also for whole numbers of any size. |x| of a complex number is rounded; the limits have ample room for this.

**Why.** Each comparison with NaN is false. So NaN fails the test and gives an event.

**Used by.** :210, :212, :434. The first two are number tests: they also run where the watcher is off.

**Open.** Nothing.

## `_host_operator` (lines 193-214)

It makes the six functions `mul`, `div`, `power`, `imul`, `idiv`, `ipower` (:217-222), which stand for `*`, `/`, `**`, `*=`, `/=`, `**=` in the five modules.

**Assumes.**
- The operator that is handed in is the one of Python that belongs to the sign. *Caller: :217-222.*
- The module was rewritten, so its signs call these functions. *Test: `bounds/stage.py:41`, `models/stage.py:51`, `holds/stage.py:46-48`; see `compile_monitored`.*
- The rule for NumPy doubles (:188). *Caller: the policy at `install`. In `holds` and `cell_models` they are tested here (:358, `models/stage.py:47`, `holds/stage.py:44`). In `bounds_second_model` they are not (`bounds/stage.py:15`, :37); there only NumPy's own error remains, see `start`.*

**Concludes.** The function that is made returns r = a∘b with nothing changed. In-place operations change a as Python does. If no event is counted:
1. *r a Python real or complex number (or a NumPy double, where the policy says so).* For finite r, a, b one of these holds: |r| ≥ 2⁻¹⁰⁰⁰; or a = 0; or b = 0 in a product. In the last two cases r has no loss. For a complex r only the modulus is looked at. If a or b is infinite, or r is NaN, nothing is claimed.
2. *r an array, a or b a number, sign `*` or `/`.* The number satisfies the conclusion of `_check_scalar_factor`. For `**` nothing is tested here; the watcher sees the power, if it is on.
3. *r a NumPy array.* No test of its entries. NumPy's own error is what remains (`start`). A power with complex entries always gives an event in `holds` and `cell_models`. In `bounds_second_model` it does not; none was found in its text.
4. *Any other r* (whole numbers, fractions, lists, discs): no test. Whole numbers and fractions are exact.

A division by 0 or an overflow in a power stops the program for Python numbers. An overflow in a product or quotient of Python numbers gives ±∞ without any sign.

**Computes.** The operation itself, then |r| < 2⁻¹⁰⁰⁰ and whether the arguments say X ≠ 0: for `*` both are not 0; for `/` and `**` a ≠ 0 and both are finite.

**Why.** Let r, a, b be finite, a ≠ 0, and b ≠ 0 in a product. Then ab ≠ 0, a/b ≠ 0 and aᵇ ≠ 0. So |r| < 2⁻¹⁰⁰⁰ would be an event.

**Used by.** The rewritten text of the five modules.

**Open.** Nothing.

## `matmul` (lines 225-228)

**Assumes.** The text was rewritten. *As for `_host_operator`.*

**Concludes.** It returns the matrix product a·b, unchanged. If a or b is a NumPy array, an event is counted, always. So no event means: no matrix product of NumPy arrays was formed with `@` in the five modules. For two PyTorch arrays this function tests nothing. The product is seen by the watcher if it is on, else by nobody.

**Computes.** Nothing of its own.

**Why.** The type is tested before the product is formed.

**Used by.** Each `@` in the five modules. All stand between arrays of PyTorch, by reading; else the stages would have events.

**Open.** Nothing.

## `_library` (lines 231-254)

It makes the functions of the replacement of Python's `math` (:257-269): with rule 0 `acos`, `cos`, `log`, `log2`; with rule 1 `asin`, `atan2`, `hypot`, `log1p`, `sin`, `sqrt`; with rule 2 `exp`. The replacement also has ∞, π, `ceil`, `factorial`, `perm`. Any other name of `math` stops the program.

**Assumes.**
- The module uses the replacement. *Test: `holds/stage.py:47` compares the object itself for the three modules there. For the other two: `compile_monitored`.*
- The library does not return 0 for cos x, and for acos x, log x or log₂x only if x = 1. *Specification: error of a few units in the last place. The exact values are far from 0: |cos x| > 2⁻⁷⁰ for a double x, and |log x|, |log₂x| and acos x are > 2⁻⁵⁴ for doubles x ≠ 1.*

**Concludes.** The function returns r = the value of the library, unchanged. If no event is counted, then |r| ≥ 2⁻¹⁰⁰⁰, or r is NaN, or r = 0 and one of these holds:
- the exact value is 0 (first argument 0, for `hypot` all arguments 0; x = 1 for `acos`, `log`, `log2`);
- an argument is not finite, for example exp(−∞) = 0.

A wrong argument, such as log 0 or the root of a negative number, stops the program.

**Computes.** The library value, then the test r ≠ 0 and |r| < 2⁻¹⁰⁰⁰, or r = 0 against the arguments.

**Why.** For rule 1 the exact value is not 0 if the first argument is not 0 (for `hypot`: one argument) and all are finite; sin x ≠ 0 for a double x ≠ 0, because π is irrational. For `atan2(y, x)` this also holds, for y ≠ 0. For rule 2 the exact value is never 0. So r = 0 is then an event.

**Used by.** `math.…` in the five modules.

**Open.** Nothing.

## `compile_monitored` (lines 331-336)

**Assumes.**
- Python's functions for the operators give the same values as the signs. *Specification: Python, `operator` and `ast`.*
- Products, quotients and powers occur in the text only in forms that are rewritten or seen elsewhere. *Tests at :293, :298, :306, :311, :318-323, :327: `@=`, `math` under another name, single names from `math` other than `comb`, `pow`, `eval`, `cmath` and the products of NumPy that are not entry by entry (`dot`, `inner`, `einsum`, `linalg`, …) are refused; a refused text gives no result. Caller: the five texts. They were gone through with a separate script. No refused form occurs, and none of the forms that would pass unseen: `import operator`, `exec`, `np.multiply` and the like. One import from a part of NumPy occurs, `legendre` (`holds/enclosures.py:19`, `models/cell_models.py:31`). It is used only for Gauss nodes: at `enclosures.py:65`, where :67-70 compare them with Arb, and at `cell_models.py:331`, for a guess.*

**Concludes.** It returns the compiled module and notes the file name for the places in the report (:335). When it runs:
1. All values are the same as with the original text. Each changed operation keeps its line number.
2. Each `*`, `/`, `**` and its in-place form goes through a function of `_host_operator`, each `@` through `matmul`, each `math.…` through the replacement. This is so also where the watcher is off.

*Not seen:* a conversion `float(x)` of an exact number. It gives 0 for |x| < 2⁻¹⁰⁷⁵ without a sign. It occurs at `holds/fields.py:53` and `:74`; that page must show that nothing is lost. The same conversion at `holds/splines.py:126` (table `bub`) is not seen either; that module is not rewritten at all, and its page says what limit is missing (this data keeps it). `//` and `%` are not rewritten; they give a whole number or an exact remainder, except that a remainder with different signs is rounded.

**Computes.** A change of the text, no numbers. An in-place operation is written out as "take, operate, put back". The target may contain no call (:298), so nothing is carried out twice with an effect.

**Why.**
1. *Every part of the text is reached.* `ast.NodeTransformer` goes through all parts of the tree (*specification: Python's documents of `ast`, read in version 3.13*). The rules for operators and attributes first go through the inner parts (285, 292, 316). The rules for imports and names do not; these have no inner expression. So nested operations and those in formatted strings are reached.
2. *Operators, 284-289.* `a*b`, `a/b`, `a**b`, `a@b` become the calls `mul(a, b)`, `div(a, b)`, `power(a, b)`, `matmul(a, b)` of this file. The name `__monitor__` stands for this file, because :350 puts it into the module before its text runs. Python evaluates the two arguments from left to right, as for the sign. By the contracts of `_host_operator` and `matmul` the function forms the same operation and returns its result unchanged. The other operators stay.
3. *In place, 291-300.* `x *= v` becomes `x = imul(x, v)`, and in the same way for `/=` and `**=`. `x` is read, the operation is done in place where Python can do it, and the result is put back, as in the original. Only the places inside the target are worked out twice, once before and once after v. The target contains no call (:298), so this has no effect of its own; it could differ only if v itself changed a name in the target. In the five modules there are two such lines, `holds/covers.py:156` and `:161`: a name times 8.
4. *`math`, 302-313.* After `import math` a line follows that binds the name `math` to the replacement. Another name for it is refused (:306), and so is each import from `math`, `cmath`, `operator` other than `comb` alone (:311), which works with whole numbers. So each `math.name` reads the replacement. By `_library` its functions return the value of Python's `math` unchanged; ∞, π, `ceil`, `factorial`, `perm` are Python's own; other names stop the program.
5. *Attributes and names, 315-328.* These rules change nothing. They refuse the names listed under "Assumes".
6. *Refused text.* Each refusal is a `require` or happens while :334 runs. So `compile_monitored` returns nothing, and :351 runs nothing.
7. *Lines.* A new call gets the place of the operation it replaces (:289, :300, :308), and :336 fills in only what is missing. The parts that :297 and :307 make from new text say line 1; they form no result.

The functions of points 2 to 4 test whether or not the watcher is on: nothing in `_host_operator`, `matmul` and `_library` asks for it. This is the last sentence of conclusion 2.

**Used by.** :351.

**Open.** Nothing.

## `_Loader.exec_module` (lines 347-352)

Exact. It reads the source file of a module, runs the text made by `compile_monitored`, and only then adds the name to the list of loaded modules. Assumptions: the search found the source file, *test :344*; Python calls this function for the names given to `install`, because the search of this file stands first (:367), *specification: Python's import*. The callers use: a name in the list means that the module in use runs from the rewritten text. Called by Python's import.

## `install` (lines 358-367)

Exact. It stores the policy and the module names and puts the search of this file in front of Python's own. Assumptions: none of the modules was imported before, *test :363*; there is one policy for the process, *test :362*. If a test fails there is no result. It returns nothing. Afterwards each first import of a named module goes through `_Loader.exec_module`. Used at `bounds/stage.py:37` (one module), `models/stage.py:47` (three), `holds/stage.py:44` (three). That the names are complete is the caller's duty. Other modules also run between start and last report, and their text is not rewritten: the columns of the splines (`holds/enclosures.py:575`, a wrapped function), the reading of data (`models/stage.py:123`, `models/cell_models.py:115`, `holds/enclosures.py:767`) and NumPy's Gauss nodes (`models/cell_models.py:331`; those of `holds/enclosures.py:65` are made before the start). No page may use the number tests for them.

## `loaded_modules` (lines 370-372)

Exact, no assumption. It returns the names of the modules that have run from the rewritten text. Used at `bounds/stage.py:41`, `models/stage.py:51`, `holds/stage.py:46`: the stage stops if a name is missing.

## `_DispatchMonitor.__torch_dispatch__` (lines 376-395)

**Assumes.**
- The watcher is on. *Caller: `start`, at `bounds/stage.py:70`, `models/stage.py:119`, `holds/enclosures.py:765`, except in the stretches named under `_state`.*
- While it is on, each PyTorch operation of the main thread comes here, and a function made of several operations comes as these operations or under its own name. *Specification: `Audit/Common/Assumptions.md`, section 4, first and third row; for the second half PyTorch 2.9, notes on extending PyTorch ([S4](../Common/Sources.md#s4-monitor)). The threads: `bounds/`, `models/` and `holds/` start none. The tests "some operation was seen" (`second_model_suprema.py:840`, `models/stage.py:131`, `holds/merge.py:61`) show only that it was on at all.*
- The operands of matrix products and of `angle`, `cos`, `cosh`, `log`, `sqrt` have 64-bit parts. The watcher does not test this. *Caller: the five modules. By a separate script each array there is made with 64 bits, as whole numbers or as truth values; a conversion to a shorter format is an event (:404-406).*
- log₂ of the card has an absolute error ≤ 1 + 2⁻²⁰ for doubles > 0, and log₂(+∞) = +∞. *Specification: `Audit/Common/Assumptions.md`, section 3 and section 8, N11; CUDA table (1 ulp) and CUDA math API for +∞, source of PyTorch 2.9.1.*
- For matrix products: a sum of products is formed in some order, a complex product by four real ones. *Specification: standing assumption on libraries (`Audit/Common/Assumptions.md`, section 5). For a complex product by three real ones see Why.*
- The four lists of names (:45-68) and the limit 2⁻¹⁰⁰⁰ (:38). *They are fixed; no other file touches them.*

**Concludes.** It returns the result of the operation as PyTorch gives it. The number of operations grows by 1. If no event is counted, then for finite operands and finite results:

| operation | what is true |
|---|---|
| `bmm`, `dot`, `mm`, `mv` | each product of two parts that are not 0 has modulus ≥ 2⁻¹⁰⁰³; so \|X′−X\| ≤ ((1+u)ᴺ−1)·Σ\|products\| for each part of an entry, with no absolute loss. Here N is the number of real products in this part: for two complex factors twice the number of complex products |
| `abs`, `asin`, `asinh`, `div`, `exp`, `hypot`, `log1p`, `mul`, `pow`, `reciprocal`, `sin` | see `_product_like` |
| `cos`, `log`, real | the library's relative bound holds, since \|X\| is never tiny: \|cos x\| > 2⁻⁷⁰; log 1 = 0 is exact, else \|log x\| > 2⁻⁵⁴ |
| `sqrt`, `cosh`, real | the same without a test: a root of a double > 0 is ≥ 2⁻⁵³⁷, and cosh ≥ 1 |
| `angle` | X′ = 0 or \|X′\| ≥ 2⁻¹⁰⁰⁰ |
| the 116 names of the list :53-68 | see `_exact` |
| any other | cannot occur: it always gives an event (:392) |

For *complex* operands of `cos`, `cosh`, `log`, `sqrt` nothing is claimed. In the five modules the only such calls stand in the class `Disc` (`covers.py:205, 211`), which is used only where the watcher is off. All others have real operands (each call found by script, then read).

For `angle`, a result 0 with X ≠ 0 is **not** noted. This does no harm to watched work: `angle` occurs only at `cell_models.py:426` and `enclosures.py:469`, where the watcher is off. NaN and ±∞ in an operand or a result give no event.

**Computes.** The name of the operation without a last underscore, so in-place operations follow the same rules. For matrix products: s₀, s₁ = `smallest_nonzero` of both factors, and e = RN(log₂s₀ + log₂s₁); an event unless e ≥ −1000. If one factor is 0 everywhere, e = +∞ and there is no event.

**Why.** *Which row.* :378-379 take one underscore off the end of the name. Lines 382-393 ask for the lists one after the other; :392 gives an event, without a condition, for a name in none of them. Each branch carries out the operation once and returns its result; :381 counts it. PyTorch does not hand over what is done inside this function (*specification: `Audit/Common/Assumptions.md`, section 4, last row; PyTorch 2.9, notes on extending PyTorch*), so the tests are not watched themselves.

*Matrix products, first half.* s₀, s₁ > 0 are never NaN. For finite factors s = +∞ only if a factor is 0 everywhere; then all products are 0. Let both be finite. The two logarithms lie in [−1076, 1026] with errors ≤ 1 + 2⁻²⁰, and their sum is rounded with an error ≤ 2200u. No event gives e ≥ −1000, so log₂s₀ + log₂s₁ ≥ −1000 − 2 − 2⁻¹⁹ − 2200u > −1003. Each part that is not 0 has modulus at least s₀ in the first and s₁ in the second factor. So a product of two such parts has modulus above 2⁻¹⁰⁰³.

*Matrix products, second half.* A part of an entry is a sum of N real products of parts, with signs; for complex factors they are those of ac − bd or of ad + bc. A change of sign is exact. Each product is 0 because a factor is 0, or has modulus above 2⁻¹⁰⁰³ > 2⁻¹⁰²². This is what the lemma in the section `_sum_of_products` of `range_monitor_numpy.md` asks for. Its conclusion is the bound, in any order and with or without fused steps.

*A complex product by three real ones.* By its document cuBLAS may form a complex product from three real ones instead of four. Then the row of the matrix products is false for one part of an entry with complex factors, and (C1) and (C2) of `Audit/Common/Assumptions.md`, section 5, hold in its place; with 0 events the loss is still negligible. `holds/enclosures.md` and `bounds/second_model_suprema.md` do not count this case: they assume (B) of these numbers (section 5), which three real products need not keep.

That the operands are finite is an assumption of the whole table; see `_product_like`.

*`cos`.* Let d be the distance of a double x to the nearest odd multiple of π/2. For |x| < 1, cos x > 1/2. For |x| ≥ 1, d > 2⁻⁶¹: x = m·2ᵉ with whole m ≤ 2⁵³ and −52 ≤ e ≤ 971, and for each e the smallest distance of m·2ᵉ⁺¹/π to a whole number is reached at a denominator of its continued fraction. Calculated for all e with 2400 binary digits, the smallest distance of x to any multiple of π/2 is 2⁻⁶⁰·⁸⁹, at 6381956970095103·2⁷⁹⁷. So |cos x| = sin d ≥ 2d/π > 2⁻⁶² > 2⁻⁷⁰.

*`log`.* For a double x ≠ 1, x > 0: x ≥ 1 + 2⁻⁵² or x ≤ 1 − 2⁻⁵³. So |log x| > 2⁻⁵⁴. For x = 1 the exact value is 0, and the relative bound gives 0.

*`sqrt`, `cosh`.* The smallest double above 0 is 2⁻¹⁰⁷⁴, its root 2⁻⁵³⁷. In all four cases X is 0 or far above 2⁻¹⁰²², where the relative bound of the library holds.

*`angle`.* An entry with X′ ≠ 0 and |X′| < 2⁻¹⁰⁰⁰ is an event (:394).

**In Lean.** `_DispatchMonitor.__torch_dispatch__.contract` (`Audit/arith/RangeMonitorTorch.lean`) covers one step, the row of the matrix products (:384-387). It assumes the bound of the card's log₂ as above. It proves that the result is handed back, and that with no event and finite parts each product of two parts that are not 0 has modulus at least 2⁻¹⁰⁰³, and that a finite sum of such products, formed in any order, fused or not, has the relative bound of the table with no absolute loss. Not in Lean: which name goes to which branch, the count of operations, and all other rows of the table (`cos`, `log`, `sqrt`, `cosh`, `angle`, the unlisted names; for the eleven names see `_product_like`).

**Used by.** PyTorch, for each operation while the watcher is on.

**Open.** Nothing in the proof by hand. Lean covers only the matrix products. That cuBLAS forms each entry as a sum of its own rounded products, and not by a method of Strassen's kind, is a standing assumption, supported by trials (`Assumptions.md`, section 5, row "Matrix products"; [P4](../Common/Sources.md#p4)). The row of the matrix products needs it.

## `_exact` (lines 398-407)

**Assumes.**
- For the listed names the result is a copy, a choice, a comparison, a rounding to a whole number, or built from sums and differences. *Specification: PyTorch.* Some names also have a form that multiplies: `round` with a number of decimals, `scatter` with a product, `arange` with a step that is not whole. *Caller: the five modules use none of these forms (my script: `round` only without argument, at `cell_models.py:140-141`; no `scatter`; `arange` only over whole numbers).*
- Sums are rounded as in IEEE 754. *Specification.*

**Concludes.** It carries out the operation and returns its result, unchanged. If no event is counted:
1. Nothing is lost below 2⁻¹⁰²²: copies and choices are exact, and each single addition or subtraction has a relative error ≤ u, whatever the size of the result. The error of a sum of many terms is the caller's matter.
2. No factor α ≠ 1 was applied in an addition (:399).
3. No floating-point number was converted to a format with parts shorter than 64 bits by a copy (:404-406). Two kinds of copy give no event: whole numbers or truth values into a shorter format, and floating-point numbers into whole numbers, where the fraction is cut off. By my script the five modules make neither on a card.

Whole numbers that become doubles are exact only up to 2⁵³. The largest ones here are degrees and indices.

**Computes.** The operation itself.

**Why.** If |a+b| < 2⁻¹⁰²² for doubles a, b, then a+b is a multiple of 2⁻¹⁰⁷⁴ and so a double. If |a+b| ≥ 2⁻¹⁰²², the relative error is ≤ u.

**Used by.** :383.

**Open.** Nothing.

## `_exact_value_nonzero` (lines 410-423)

**Assumes.** The name is in the list :45-46, and the operands are as PyTorch hands them over: arrays or numbers. *Caller: :435, reached only from :389.* The operands are read before an in-place operation changes them. *Caller: :435 stands before :436.*

**Concludes.** One output, a truth value for each entry (or one for all). It answers "must a small result be reported?":

| name | yes if |
|---|---|
| `mul` | both factors ≠ 0 |
| `div` | numerator ≠ 0 and divisor finite |
| `pow` | base ≠ 0, base and exponent finite |
| `exp`, `reciprocal` | argument finite |
| `hypot` | one argument ≠ 0 |
| `abs` (complex), `asin`, `asinh`, `log1p`, `sin` | argument ≠ 0 |

For finite operands: if the answer is "yes", then X ≠ 0 or X is not defined. If it is "no", then X = 0 or X is a power of 0; the powers 0⁰ = 1 and 0 to a negative exponent, which is not defined, give no small result. NaN counts as "≠ 0" and as "not finite".

**Computes.** Comparisons with 0 and tests for finite numbers. No rounding. A complex number is ≠ 0 if one part is.

**Why.** A product of numbers ≠ 0 is ≠ 0, and so for quotients and powers. exp x > 0. sin x ≠ 0 for a double x ≠ 0, because π is irrational. asin, asinh and log(1+x) vanish only at 0.

**In Lean.** `_exact_value_nonzero.contract` (`Audit/arith/RangeMonitorTorch.lean`), for one entry. For finite operands and an exact value X that is defined: the answer "yes" gives X ≠ 0, and the answer "no" gives X = 0 or the power 0⁰ = 1. Of `asin`, `asinh` and `log1p` it uses only that X has the right sine, hyperbolic sine or exponential and is 0 if the argument is 0. That operands which are not finite count as said above is read from the definition; the theorem does not speak of them.

**Used by.** :435.

**Open.** Nothing.

## `_product_like` (lines 426-441)

**Assumes.**
- The watcher is on, and `report` later gives 0 events. *Caller: :389; for the demand see `report`.*
- The library returns 0 where X = 0, and 1 for the real power 0⁰. If |X| ≥ 2⁻¹⁰²², then |X′−X| ≤ ku|X| with some k ≤ 8. If 0 < |X| < 2⁻¹⁰²², then |X′| < 2⁻¹⁰⁰⁰. *Specification: IEEE 754 for real products and quotients; the CUDA table for exp, pow, hypot, sin, asin, asinh, log1p, whose errors are counted in units of the last place; for the zeros `Audit/Common/Assumptions.md`, section 8, N31.* For what PyTorch itself builds from them (powers, complex product and modulus, exp(iy)): *specification, `Audit/Common/Assumptions.md`, section 8, L1 and L5; source of PyTorch 2.9.1 with the CUDA table.* PyTorch may form x/c as x·(1/c), and c/x as two operations, 1/x and then c·(1/x). The watcher sees both of the latter, so nothing is lost below 2⁻¹⁰⁰⁰, but the error is then up to 2u+u², not u.
- The operands are finite, apart from the harmless cases named below. The watcher does not test this, and *an overflow can leave no trace.* Example by hand: x = 2¹⁰⁰⁰, y = 2¹⁰⁰. The held product is +∞. Then 1/(xy) is held as 0. There is no event, and all later numbers are finite, but the exact value is 2⁻¹¹⁰⁰. So only divisors, bases with negative exponents and arguments of exp matter; ∞ in a product, a sum or a root gives ∞ or NaN, never a small number. Each page that names the watcher must say this for its own lines. *Caller, by two readings of the watched lines:*
  - `enclosures.py` (its page, "The range monitor"): the divisors are half widths, sides, scales, ρ−1, values k ≠ 0 and heights of arcs; the bases are finite because :491 puts 1 for infinite bounds; the exponential at :523 has an argument ≥ 0.
  - `cell_models.py` (its page, the items on small results): the same with :461; the arguments of exp are cut at −230 (:235, :495) and −300 (:556), and at :502 the argument is ≥ 0. Only the divisor at :553 can be infinite. It comes from a guess and only chooses a degree.
  - `second_model_suprema.py`: the divisors are half widths, ρ−1, numbers of angles and L₀²t, all finite (its page, `_sub_cell_suprema`). The bases at :178, :329, :349 and :350 can be +∞, but the exponents are ≥ 0: cut at 0 in :176-177; p_d ≥ 0 by the conclusion of `counted_degrees` on the page of `bounds/cell_polynomials.py`; 0, 1, 2, … in :349-350. So ∞ gives 1 or ∞, never a small number. The exponentials (:370, :373, :495) have finite arguments, since the nodes lie inside the sub-cells and these are not too thin (:413-415).

**Concludes.** It returns the result of the operation, unchanged. A whole number that meets an array of doubles counts after its conversion to a double (exact up to 2⁵³). If no event is counted, then for each entry with finite operands and finite X′:
1. *Real results in floating-point numbers, of all eleven names except the modulus of a real number; and the modulus of a complex number:* X = X′ = 0, or |X| > 2⁻¹⁰⁰¹ and |X′−X| ≤ ku|X|. The power 0⁰ is 1 in both. *The modulus of a real number* is exact, but it is not looked at (:427-428): it can be as small as 2⁻¹⁰⁷⁴ without an event.
2. *Product of two complex numbers:* X = X′ = 0, or |X| ≥ 2⁻¹⁰⁰¹ and |X′−X| ≤ 3u|X|. This holds for the modulus only. **One part of the result can have lost all its digits.**
3. *exp(iy) for real y:* each part has an error ≤ 16u + 2⁻⁹⁹⁹. No event is possible here, because the modulus is 1.
4. *Any other complex result* (quotient, power, sine and so on of complex numbers): nothing is claimed beyond this: the modulus of X′, as the card forms it, is ≥ 2⁻¹⁰⁰⁰, or X = 0, or X is the power 0⁰. In the watched stretches of the three modules none was found, in one reading.
5. The result has 64-bit parts, or it consists of whole numbers. Not tested in two cases: the modulus of real numbers (:427), and a power whose base is the number 0 and whose exponents are whole numbers (:437).
6. A number that is a factor or a divisor satisfies the conclusion of `_check_scalar_factor`. No quotient was rounded to a whole number (:429).

If an operand is infinite, nothing is claimed: X′ = 0 gives no event for x/∞, 1/∞, exp(−∞) and powers of ∞. NaN gives no event.

**Computes.** The operation, |X′| (for complex results with rounding), and the test |X′| < 2⁻¹⁰⁰⁰ joined with `_exact_value_nonzero`. The modulus of a real number is exact and is not looked at.

**Why.** The operation is carried out once (:428 or :436) and its result returned. In all cases below, "no event" means that |X′| ≥ 2⁻¹⁰⁰⁰, as the card forms the modulus, or `_exact_value_nonzero` says "no" (:440).

*Conclusion 1.* The modulus of a real number changes only the sign. For the rest: if X = 0, the library returns 0. Let X ≠ 0. For finite operands the answer is then "yes", or X is a power 0⁰ = 1. No event gives |X′| ≥ 2⁻¹⁰⁰⁰. A value 0 < |X| < 2⁻¹⁰²² is impossible, because the library would then give |X′| < 2⁻¹⁰⁰⁰. So the relative bound holds, and |X| ≥ 2⁻¹⁰⁰⁰/(1+8u) > 2⁻¹⁰⁰¹.

*Conclusion 2.* z = a+ib, w = c+id, X = zw. By L1 the held parts are RN(p₁ − p₂) and RN(p₃ + p₄) with p₁ = RN(ac), p₂ = RN(bd), p₃ = RN(ad), p₄ = RN(bc). As X′ is finite, all these numbers are finite. If z = 0 or w = 0, all products are 0 and X = X′ = 0. Otherwise the answer is "yes".
- Each product has an error ≤ u|product| + 2⁻¹⁰⁷⁵. The sum of two doubles has an error ≤ u|sum|, also below 2⁻¹⁰²². So the error of the real part is at most (1+u)·(u(|ac|+|bd|) + 2⁻¹⁰⁷⁴) + u|Re X|, and that of the imaginary part at most (1+u)·(u(|ad|+|bc|) + 2⁻¹⁰⁷⁴) + u|Im X|.
- (|ac|+|bd|)² + (|ad|+|bc|)² = |z|²|w|² + 4|ab||cd| ≤ 2|z|²|w|², because 2|ab| ≤ |z|² and 2|cd| ≤ |w|². And |z||w| = |X|.
- Together |X′ − X| ≤ (√2(1+u) + 1)·u|X| + √2(1+u)·2⁻¹⁰⁷⁴ < 2.4143u|X| + 2⁻¹⁰⁷³.
- Suppose |X| < 2⁻¹⁰⁰¹. Then |X′| < 2⁻¹⁰⁰¹(1+3u). The card forms the modulus with an error ≤ (5u+4u²)|X′|, or ≤ 3·2⁻¹⁰⁷⁴ if |X′| < 2⁻¹⁰²² (L1). So it finds a number below 2⁻¹⁰⁰⁰, and there is an event. Hence |X| ≥ 2⁻¹⁰⁰¹.
- Then 2⁻¹⁰⁷³ ≤ 2⁻¹⁹·u|X|, and |X′ − X| < 3u|X|.

If one product is fused with the sum, one rounding is missing and the bound holds as well. *A lost part:* z = 2⁻⁶⁰⁰ + i, w = 2⁻⁶⁰⁰. The real part is 2⁻¹²⁰⁰ and is held as 0. The modulus is 2⁻⁶⁰⁰, so there is no event.

*Conclusion 3.* The exact value has modulus 1, so L1 gives |X′ − X| ≤ 16u, and each part has at most this error. If the library treats a part near 0 by itself, let c = sin y or cos y be this part. For |c| < 2⁻¹⁰²² the held part is below 2⁻¹⁰⁰⁰ by the second assumption, and the error is below 2⁻¹⁰⁰⁰ + 2⁻¹⁰²² < 2⁻⁹⁹⁹. Both are within the bound. The held modulus is above 1 − 2·(16u + 2⁻⁹⁹⁹), and the one the card forms is above 1/2. So no event.

*Conclusion 4* is the meaning of "no event" above. If the answer is "no", X = 0 or X is a power of 0; of these only 0⁰ = 1 and 0 are finite.

*Conclusion 5.* A result with shorter parts is an event at :439. The line is passed over at :428, and at :437 if the result has no floating-point numbers or the answer is the single value "no" of Python. The answer is a single value of Python only if no array of floating-point numbers takes part in it and, for `mul`, no array at all. For finite operands, one of them an array, this leaves the number 0 as base with whole exponents, and the number 0 divided by whole numbers; the latter is an event at :434.

*Conclusion 6.* :431-434 test each number among the first two operands of `mul` and `div`. :429-430 count every rounding of a quotient to a whole number.

**In Lean.** `_product_like.contract` (`Audit/arith/RangeMonitorTorch.lean`) covers one step, the test of :440. The result is handed back, and there is no event exactly if the operation is the modulus of a real array or no entry is both tiny and answered "yes". This is for results in floating-point numbers; for whole numbers and truth values the program makes no test (:437), and the definition in Lean does not say so. With no event it proves conclusion 1 and conclusion 2. For conclusion 1 the library's bound, with k ≤ 8, is assumed. For conclusion 2 the parts of the product are those of the card (L1), and the modulus as the card forms it has relative error ≤ 5u+4u² (L1). If that modulus overflows, the theorem asks that the result has modulus at least 1; this is assumed, not proved. Not in Lean: conclusion 3, which is the assumed error of the library itself; conclusions 5 and 6 and the events of :429-439; and that the power 0⁰ is 1 on the card. Conclusion 4 is only the statement of when there is no event.

**Used by.** :389.

**Open.** Nothing in the proof by hand. Lean covers only the test of :440, and the assumptions named under In Lean are supplied by no theorem.

## `_state` (lines 453-461)

Used as `state` (:464) and as `free()` = "watcher off" (:467-469).

**Assumes.** The parts of a program enclosed by it end in the reverse order in which they began. *Specification: Python's `with`.*

**Concludes.** Inside the block:
1. The watcher is on or off as asked.
2. NumPy stops the program when it reports an underflow, also if the watcher is off, unless the second argument is false; then NumPy says nothing.
3. The number tests of the five modules, `need` and `disc` go on counting.

After the block, also if it ended with an error, watcher and NumPy setting are as before. No count is changed.

**The watcher is off** in `holds/enclosures.py` at 44-49, 320-322, 329-331, 677-751; in `models/cell_models.py` at 114-115, 148-150, 215-233, 236-238, 682-687, 696-698, 706-707, 712-713; in `bounds/second_model_suprema.py` at 202-213, 377-391, 405-407, 554-558; at `models/stage.py:122-123`; and in the functions named under `wrap`. It is also off before `start`. **It is also off in every function while it is called from such a place**, also if the same lines are watched in other calls. Examples: `second_model_suprema.py:360-374` when called at :380, and :308-314, :356-358 when called at :406-407; `enclosures.py:286-342` when called at :694, and :344-433 at :728; `cell_models.py:259-284, 566-575` when called at :684, :687, :697. For work there no page may name this file as supplier, except for number tests, `need` and `disc`. `cell_models.py:121` switches it on again inside, for the making of a cell.

**Computes.** Nothing.

**Why.** The earlier state is read first and set again in a part that Python always runs. NumPy's setting is handled by its own `errstate` in the same way.

**Used by.** :469, :476, `cell_models.py:121`, and all uses of `free()`.

**Open.** Nothing.

## `wrap` (lines 472-478)

Exact. For a function f it returns a function g with the same values. Each call of g runs f inside `_state` with the given two switches. Assumption: the switch :106 is 0, *because nobody calls `_discarded_values`* (search in the whole program). Used with the watcher off and NumPy's error on: `holds/fields.py:98` (`legendre_values`), `holds/enclosures.py:277` (the columns of the splines) and `:284` (`_bounds`), `models/cell_models.py:447` (`_primitive_bounds`). Used with both off: `cell_models.py:369` (`_sampled_deviation`); its numbers only set tolerances (:601). The callers use that f runs unwatched and that `disc` is therefore allowed in it.

## `need` (lines 495-498)

**Assumes.** The events are read later in the same process and must be 0. *Test: see `report`. Both calls are made between start and last report.* `lo` is a double ≥ 0. *Caller: 10⁻¹⁰⁰ at `second_model_suprema.py:201`, 2⁻⁴⁰⁰ at `holds/fields.py:94`.*

**Concludes.** No returned value. If no event is counted, each part of an entry of v is 0, or NaN, or has modulus ≥ `lo`. The test works also where the watcher is off. **It says nothing against NaN, infinity, or an array of zeros.** So the callers need their own test for finite numbers.

What the callers get:
- `second_model_suprema.py:201`: the largest modulus of all entries of the *whole batch* is 0, NaN or ≥ 10⁻¹⁰⁰. Nothing follows for a single matrix of the batch.
- `fields.py:94`: each held Legendre value is 0, NaN or ≥ 2⁻⁴⁰⁰ in modulus.

**Computes.** `smallest_nonzero`(v) ≥ `lo`. Exact.

**Why.** By the contract of `smallest_nonzero`. That number is never NaN, so a NaN in v cannot fail the test.

**Used by.** `second_model_suprema.py:201`; `fields.py:94`, that is each call of `legendre_values`: `enclosures.py:688, 689, 710`, `cell_models.py:265`.

**Open.** Nothing.

## `disc` (lines 501-514)

**Assumes.**
- a is a real number or a real array; the callers hand over moduli, so a ≥ 0 or NaN. *Caller: `holds/covers.py:173` (modulus of the centre of each new disc), `:191` (modulus of a factor), `:196`, `:203` (moduli before 1/c and before a root), `models/cell_models.py:424`, `holds/enclosures.py:466` (modulus before a quotient).*
- For an array the watcher is off. *Test :509; if it fails there is no result. The callers run inside `_bounds` and `_primitive_bounds`, both wrapped.*
- The events are read later and must be 0. *Test: see `report`.*
- The limits are 2⁻³⁰⁰ and 2²⁰⁰ (:41). They are never changed.

**Concludes.** No returned value. For an array the number of operations grows by 1. If no event is counted:
- *a number:* a = 0, or a is not finite, or 2⁻³⁰⁰ ≤ a ≤ 2²⁰⁰;
- *an array, `div` false:* each entry is 0, NaN, or ≥ 2⁻³⁰⁰. No upper limit, +∞ passes;
- *an array, `div` true:* each entry is ≤ 2²⁰⁰, or +∞, or NaN. No lower limit.

So before 1/c, a root or a quotient the caller has the upper limit from this call and the lower limit from the making of the disc. `Disc.select` (`covers.py:222-227`) makes discs without a call; it only takes entries of tested ones. That infinity and NaN pass is meant: the two functions mark such discs at the end (`cell_models.py:438-442`, `enclosures.py:477-481`).

**Computes.** Two exact comparisons.

**Why.** Each case is the negation of the mark that is noted.

**Used by.** The six lines above. The class `Disc` is used only in `enclosures.py:435-483` and `cell_models.py:372-444`.

**Open.** Nothing.

## `start` (lines 579-584)

**Assumes.** The process runs one unit, and the modules are already rewritten. *Caller: `bounds/stage.py:70`, `models/stage.py:119`, `holds/enclosures.py:765`, each once in a process (`driver/worker.py:376`); the tests with `loaded_modules` stand before.*

**Concludes.** No returned value.
1. The watcher is on.
2. From now on NumPy stops the program in the main thread when it reports an underflow. This stays so after `stop`. Only `_state` with its second switch false suspends it. The two modules that change NumPy's settings change only those for division by 0 and undefined results (`second_model_suprema.py:105, 149`, `cell_models.py:90`). Nobody in `bounds/`, `models/`, `holds/` catches the error.
3. NumPy has just raised the error in each of 340 examples (:527-576): products, quotients and powers of doubles and complex doubles, as numbers and as arrays of 1, 7, 64 and 1001 entries, also in place and in strides, and `linspace`, `outer`, `prod`.
4. No count is set to 0. Events of the number tests from before the start enter the first report.

What the callers use: an entry-by-entry product, quotient or power of NumPy arrays that lost digits below 2⁻¹⁰²² has stopped the program. Before the start, for example when the tables are made, NumPy is silent, except inside blocks of `_state`.

**Computes.** Nothing.

**Why.**
1. :584 calls `_activate(True)`. If there is no watcher, it makes one and PyTorch puts it to work (445-447); if there is one, it stays. In both cases the watcher is on.
2. :581 sets NumPy's answer to an underflow to "raise an error"; the other three kinds stay as they are. It is called outside of every `errstate` block, so no block takes the setting back. `stop` changes the watcher only (:588). `_state` sets "raise" or "ignore" for its block, and `errstate` puts the old setting back (458-461). The other three blocks name only division by 0 and invalid operations (`second_model_suprema.py:53, 105, 149`, `cell_models.py:90`). The three folders contain no `except`, so the error reaches the end of the unit, which then has no result.
3. All three stages run with the test on (:582): `bounds/stage.py:15` asks for it, and the other two take the policy :98. :571-576 carry out each example. If one raises no such error, `require` stops the program. An overflow or a division by 0 raises none, because only underflow is set to do so. So after :583 each example has raised it for an underflow. Their number: 12 at 530-541. For each of the 4 lengths, 2 formats, and 1, 3, 3, 3 places there are 16, that is 10·2·16 = 320. Two more for each length at 565-566 are 8. Together 340.
4. No line of `start`, `check_numpy_raises` and `_activate` touches a count. The examples use NumPy only and run before the watcher is on.

What the callers use is conclusion 2 together with the second row of section 4 in `Assumptions.md`: NumPy reports the underflow of such an operation (section 8, L19 there; source of NumPy 2.5.5). The 340 examples do not prove this.

*Remark: the modulus.* The modulus of a complex array gives no report, so no page may name `start` for it. (In a trial with NumPy 2.4.6 sin, `hypot` and complex products did report.) The five modules take moduli of complex NumPy arrays only at `second_model_suprema.py:80, 113, 122, 123, 157, 161`. *There nothing is lost.* The page of that module says why, under `t_bounds` and `theta_bounds`: `:414-415` returns no result unless the half widths of all pieces are ≥ 1.2·10⁻⁷. The points T and Θ of an arc have imaginary parts (half width)·b·sin((k+½)π/32) with b ≥ 0.304, so ≥ 1.7·10⁻⁹.
  - :113, |T| and |1−T| ≥ 1.7·10⁻⁹. :157 and :161, |sin Θ| and |cos Θ| ≥ sinh|Im Θ|, the same bound.
  - :122, the imaginary part is at least r_c·L₀/(L₀²+r_c²) ≥ 0.04, for 10 ≤ L₀ ≤ 100 and 10 ≤ r_c ≤ 200 (`defect/ranges.py:74-75`).
  - :80 and :123 take moduli of differences. Each part of the numbers subtracted is 0 or ≥ 10⁻³⁴, and one of the two numbers is ordinary or 0. So each part of the difference is 0 or ≥ 10⁻³⁴, far above 2⁻¹⁰²².

  At :80 there is a second reason: |c−1| + |c+1| ≥ 2. If one of the two moduli is so small that it loses digits, the loss is below 2⁻¹⁰²¹, far less than the reserve of 15000u that `bernstein_radius` has.

**Used by.** The three lines above.

**Open.** Nothing.

## `report` (lines 591-607)

**Assumes.**
- The watcher is on. *Test :593. A call inside `free()` gives no result.*
- It is called by the main thread. *Test :594.*
- The counts were empty when the process began. *Caller: one process runs one unit, `driver/worker.py:343, 376`. Otherwise there would only be more events.*
- Reading a number from a card waits for the work before it. *Specification: PyTorch, CUDA; one stream.*

**Concludes.** Three returned values (ops, n, places). Changed: the sums, the events of the number tests and the number of operations are set to 0; no mark waits any more; the watcher is on again.
1. **n = 0 exactly if since the last report, or since the process began, no mark was true and no event was counted.** This covers the watcher, the number tests, `need` and `disc`.
2. If n > 0, n can be smaller than the true number: marks of two cards at one line count once.
3. ops = the number of operations that the watcher saw, plus the calls of `disc` with an array. `disc` is called with the watcher off, so ops > 0 alone does not show that the watcher saw anything. It is on when `report` is called (:593).
4. places: for each place with events its name and count. Only for the reader.

**What a page may conclude from n = 0:** for an operation that ran after `start`, with the watcher on, the row of its name under `__torch_dispatch__`; for a number of Python in one of the five modules the conclusions of `_host_operator` and `_library`, watcher on or off; for NumPy arrays nothing, there `start` is the supplier; for `need` and `disc` their conclusions. Always only for finite operands. Never for the difference of two watched numbers: two numbers above 2⁻¹⁰⁰⁰ can differ by 2⁻¹⁰⁵².

**The demand n = 0.**
- `bounds_second_model`: one report per unit (`bounds/stage.py:74`), added up (:97), tested at `second_model_suprema.py:840`.
- `cell_models`: one per cell (`models/stage.py:126-128`), added up (:198), tested at :201.
- `holds`: one per cell and one at the end (`enclosures.py:768-770, 777-779`), added up at `merge.py:131`, tested at :155 with `holds/stage.py:74`. The units with the columns (`holds/stage.py:34-41`) do not run under this file.
- All three again at `final.py:241`, and `holds` also at `models/stage.py:155`.

After the last report no function of the five modules multiplies or divides in that process.

**Computes.** Sums of whole numbers, exact.

**Why.** *Conclusion 1.* `_flush` adds all waiting marks. A sum is written to the table of places only if it is not 0, an event count is at least 1. If two entries get the same name, one replaces the other, and both are > 0. So the total is 0 exactly if there is no entry.

**Used by.** `bounds/stage.py:74`, `models/stage.py:126`, `holds/enclosures.py:768, 777`.

**Open.** Nothing.

## Other functions

| name, lines | what it is |
|---|---|
| `_nonzero` 118-119, `_finite` 122-127 | parts of `_exact_value_nonzero` |
| `_site` 141-149 | glue: finds the line of the five modules for the report |
| `_host_scalar_types` 187-190, `_host_operator.apply` 194-213 | parts of `_host_operator` |
| `_library.value` 238-253, class `_MathProxy` 257-269 | parts of `_library` |
| `_call` 276-277, `_Rewriter.__init__` 281-282, `_Rewriter.visit_BinOp` 284-289, `_Rewriter.visit_AugAssign` 291-300, `_Rewriter.visit_Import` 302-308, `_Rewriter.visit_ImportFrom` 310-313, `_Rewriter.visit_Attribute` 315-324, `_Rewriter.visit_Name` 326-328 | parts of `compile_monitored` |
| class `Policy` 90-98 | glue: the three switches of `install` |
| `_Loader.find_spec` 340-345 | glue: finds the source file of a module named in `install` |
| `_activate` 444-450 | part of `_state`, `start` and `stop`: switches the watcher |
| `free` 467-469 | glue: `_state` with the watcher off |
| `wrap.g` 474-477 | part of `wrap` |
| `_numpy_underflow_cases` 527-566 with `vec` 545-548, `check_numpy_raises` 569-576 | parts of `start`: the 340 examples. They test a specification, they prove nothing |
| `stop` 587-588 | glue: watcher off. NumPy's setting stays |
| `count_op` 173-174, `_discarded_values` 481-487 (as `discarded_values` 490), `log2_least_modulus` 517-524 | never called |
