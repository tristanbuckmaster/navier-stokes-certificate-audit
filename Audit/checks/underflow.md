# checks/underflow.py

The matrix of a cell uses scalars (budgets, charges, lengths) that the host makes with ordinary doubles. The bounds for their rounding errors need that no product, quotient or power falls below 2⁻¹⁰²², where doubles lose digits, and that none overflows. This file makes the scalars a second time with a special class of doubles, `Followed`. It gives the same numbers and records the size of each product, quotient and power. This second computation is called the *rerun*, the four recorded numbers the *record*.

The record is stored by `checks/underflow_stage.py:29`, joined and tested at `checks/underflow_stage.py:38-42`, and read by `final.py:805-807` and by the clause at `checks/side_conditions.py:616-624`. The rerun is the supplier of "no underflow, no overflow" for `cells/budgets.py`, `cells/charges.py` and parts of `cells/leaf_data.py`.

Notation: u = 2⁻⁵³, RN is rounding to the nearest double. "Later test" is used as in `Audit/Common/Words.md`, section 4. The rerun covers the calls in the table of section `cell_range`, and nothing else.

The proofs are by hand (29 December 2026). A second reader went through that of `cell_range` and corrected it. Lean covers only `_note` and `checked_single.single` (`checks/underflow.lean`). Equal bits of the powers in two processes (`cell_range`) rest on a record of the certified run, not on a document or a test.

## `gradual_underflow` (lines 34-37)

**Assumes.** Doubles are stored in the format of IEEE 754, and Python's `struct` gives and reads their 64 bits. *Specification: `Audit/Common/Assumptions.md`, section 8, N33.*

**Concludes.** One output, true or false. Nothing is changed. True means: in this process, at this moment, the four operations below gave their exact results. So numbers below 2⁻¹⁰²² were not replaced by 0, neither as results nor as operands.

It says nothing about other processes. They have their own test, with the same four operations: `arith/float_checks.py:152`, called at the start of each unit of each stage (`driver/worker.py:256`, `driver/worker.py:370`) and in each process that makes leaves (`cells/block_leaves.py:726`).

**Computes.** 2⁻¹⁰²² divided by 2; twice 2⁻¹⁰²³; the sum of 2⁻¹⁰⁷⁴ with itself; 2⁻¹⁰⁷⁴ times 1. The operands are made from their bits at the call, so no result can be prepared in advance. The bits of the results are compared with those of 2⁻¹⁰²³, 2⁻¹⁰²², 2⁻¹⁰⁷³, 2⁻¹⁰⁷⁴.

**Why.** All four exact results are doubles. If small results were replaced by 0, the first would be 0. If small operands were replaced by 0, the second and the fourth would be 0.

**Used by.** `underflow_summary`, line 187. The function of the same name in `arith/float_checks.py:83-86` is a copy.

**Open.** Nothing.

## `_note` (lines 40-49)

**Assumes.**
- The value is a double, ±∞ or "not a number". *Caller: lines 56, 61, 64, 67, each with the result of one operation on doubles.* A complex result (a power of a negative number) cannot be turned into a double at line 49, and Python stops.
- The flag says whether the operands that could make the exact result 0 are all different from 0. *Caller: the same four lines.*
- Nobody else changes the record at the same time. *Caller: a unit of the stage is a process of its own (`driver/worker.py:376`), and `cell_range` starts no threads.*

**Concludes.** Outputs: the returned value, which is the same double in the class `Followed`; and the record (s, g, z, N) in the global list of line 23, which is changed:

| value v | s, smallest | g, largest | z, zeros | N, count |
|---|---|---|---|---|
| 0 or −0 | same | same | +1 if the flag is true | +1 |
| not 0, also ±∞ | the smaller of s and abs v | the larger of g and abs v | same | +1 |
| not a number | same | +∞ | same | +1 |

After any number of calls since the start value (+∞, 0, 0, 0): **if z = 0 and g < ∞, then every noted value is finite, every noted value different from 0 has size between s and g, and a noted 0 had an operand 0** (a factor, the numerator, or the base).

**Computes.** Comparisons only, no rounding.

**Why.** Line 47 asks whether "size ≤ g" fails. This comparison is false for "not a number", so such a value reaches line 48 and sets g = +∞. Later values cannot lower g. The rest is induction over the calls.

**In Lean.** `checks.underflow._note.contract` (`checks/underflow.lean`): a call returns its value and counts one, and after any sequence of calls since the start value, z = 0 and g < ∞ give the statement in bold. A call is a pair of the value and the flag. Not in Lean: the class `Followed`, that the flags are right (Assumes), and that nobody else changes the record.

**Used by.** The four methods below.

**Open.** Nothing.

## `Followed.__mul__` (lines 55-56)

**Assumes.**
- a is a double of the class `Followed`; b is a double, an integer or a fraction. *Caller: Python calls the method for each product with a factor of this class, in the formulas that `cell_range` runs.*
- The method runs also if the other factor stands on the left and is a plain double, an integer or a fraction. *Specification: Python's language reference on reflected operations. The class is a subclass of the doubles and defines the reflected product (line 58 gives it the same function), so its method comes first.*
- No NumPy number stands on the left of a followed number. There NumPy's own method would run, and the result would be a plain number. *Caller: NumPy numbers occur in these formulas only at line 119, on the right side, and at `cells/charges.py:395-406`, see section `cell_range`.*

**Concludes.** Outputs: the returned number r = RN(ab), of the class `Followed`, and the record, changed by `_note` with the flag "a ≠ 0 and b ≠ 0".
1. r is the same double that Python gives for plain numbers.
2. If the record later has z = 0, s ≥ 2⁻¹⁰²² and g < ∞, and a, b are finite, then r = 0 only if a = 0 or b = 0, and |r − ab| ≤ u|r|. Here b means the double RN(b). For an integer above 2⁵³ or a fraction this can be another number, off by one more rounding.

**Computes.** r = RN(a · RN(b)). For a double b, RN(b) = b.

**Why.** For 1: both ways turn b into a double first and then use the product of the processor. For 2: r = 0 with both factors different from 0 would raise z. Otherwise r = 0 is exact, or |r| ≥ 2⁻¹⁰²². Then 2ᵉ ≤ |r| < 2ᵉ⁺¹ for some e ≥ −1022, and the rounding error is at most 2ᵉ⁻⁵³ ≤ u|r|.

**Used by.** All products in the calls of `cell_range`.

**Open.** Nothing.

## `Followed.__truediv__` (lines 60-61)

**Assumes.** As for `Followed.__mul__`; the followed number a is the numerator.

**Concludes.** Outputs: r = RN(a/b), of the class `Followed`, and the record, changed with the flag "a ≠ 0".
1. r is the same double that Python gives for plain numbers. This includes line 119, where b is a NumPy double: both use the quotient of the processor.
2. If b = 0, Python stops with an error. Nothing in this file catches it, so the stage gives no result.
3. If the record later has z = 0, s ≥ 2⁻¹⁰²² and g < ∞, and a, b are finite, then r = 0 only if a = 0, and |r − a/b| ≤ u|r|. Here b means the double RN(b), as for the product.

If b = ±∞ and a = 0, then r = 0 and only N grows. If b = ±∞ and a ≠ 0 is finite, then r = 0 and z grows.

**Computes.** r = RN(a / RN(b)).

**Why.** As for the product.

**Used by.** Quotients in the calls of `cell_range` with a followed numerator.

**Open.** Nothing.

## `Followed.__rtruediv__` (lines 63-64)

**Assumes.** As for `Followed.__mul__`; the followed number a is the denominator, and the numerator b is a plain double, an integer or a fraction.

**Concludes.** Outputs: r = RN(b/a), of the class `Followed`, and the record, changed with the flag "b ≠ 0". Conclusions 1 to 3 of `Followed.__truediv__` hold with a and b exchanged.

**Computes.** r = RN(RN(b) / a).

**Why.** As for the product.

**Used by.** Quotients in the calls of `cell_range` with a plain numerator, such as the eigenvalues at `cells/budgets.py:50` and `cells/budgets.py:56`.

**Open.** Nothing.

## `Followed.__pow__` (lines 66-67)

**Assumes.** The followed number a is the base and the exponent is the integer 2. *Caller: this is the only exponent in the formulas that `cell_range` runs: `cells/budgets.py:50, 56, 139, 140, 144`, `cells/charges.py:71, 73, 195, 198-199, 289-290, 325, 327-330, 373, 375, 403, 405` and line 145 of this file.* The exponent −1/2 at `cells/budgets.py:78` is not reached, since a length different from 0 is always given.

**Concludes.** Outputs: r, the square of a as Python gives it, of the class `Followed`, and the record, changed with the flag "a ≠ 0".
1. r is the same double as for a plain a, because the same function of Python is called.
2. If the square overflows, Python stops with an error, and the stage gives no result.
3. If the record later has z = 0 and g < ∞, then r = 0 only if a = 0, and otherwise r ≥ s.

Nothing is claimed about the rounding error of the power. The page `cells/charges.md` takes it from `Audit/Common/Assumptions.md`, section 5 (`pow` of the C library).

A power with a followed exponent and a plain base would not be noted; it does not occur.

**Computes.** The power function of the C library at (a, 2).

**Why.** 3 is the conclusion of `_note`.

**Used by.** All squares of followed numbers in the calls of `cell_range`.

**Open.** Nothing.

## `followed` (lines 89-97)

Exact. It returns a copy of a nested structure of dictionaries and lists in which every double, also a NumPy double, is replaced by the same double of the class `Followed`. Keys, integers, texts and "nothing" stay as they are. The entries named `al` (labels) and `N` (an integer) are copied without change. The argument is not changed. The callers use: values are equal, and **every double in the structure is followed afterwards**. Doubles inside a tuple would stay plain, because the function does not open tuples. This does not happen. The suprema are a tuple of three at the top, which line 115 opens itself; inside there are only dictionaries and lists (`cells/leaf_setup.py:392-394`). The bounds of a cell are dictionaries and lists read from a JSON file (`data/read.py:856-857`), and all their bounds are doubles (tests at `cells/charges.py:127-130`, `cells/charges.py:143-145`). Used at lines 112 and 115, and by itself. Open: nothing.

## `_lowered` (lines 100-101)

Short contract, since `mode_charges` receives this function as an argument.

**Assumes.** x is a fraction or a double whose conversion to a double does not stop. *Caller: line 152 with the five default weights, which are fractions; lines 166 and 170 with the weights of `BlockRules.weights`, which are fractions made from doubles (`cells/leaf_setup.py:211-236`).*

**Concludes.** Outputs: one double r of the class `Followed`, and the record, changed for one product. r is the same double that `shade_down` (`cells/leaf_setup.py:29-31`) gives for x. So the contract of `shade_down` holds: r ≤ x for the inputs named there.

**Computes.** With y = RN(x) and the double γ next to 10⁻¹⁵: r = RN(y − RN(γ|y|)). The product is noted.

**Why.** Both functions do the same three operations in the same order, and `Followed` gives the same doubles as plain numbers.

**Used by.** Lines 152 and 170 directly; line 166 hands it to `mode_charges`, which applies it at `cells/charges.py:327-329` and `cells/charges.py:336`.

**Open.** Nothing.

## `cell_range` (lines 104-171)

**Assumes.**
- S is the setup from which the leaves are made. *Caller: `checks/underflow_stage.py:27` calls `leaf_setup_of` with the same data and store as `count/leaf_stage.py:44`. Only the stored columns are left out; the formulas below do not read them.*
- The list of harmonics is that of the leaves. *Caller: `checks/underflow_stage.py:29` passes the reader at `data/read.py:941-944`; the leaves take the harmonics from `data/read.py:946-956`. Both read the same table of the same file.*
- Every set of options in use is tested. *Caller: `checks/underflow_stage.py:20` and `checks/underflow_stage.py:36` go through the list of `option_sets`, page `cells/leaf_setup.md`.* For each set all blocks 0 ≤ l ≤ top are tested, also those that other options govern. So a range of leaves that goes over a change of the options (not tested; `run`, Why, in `count/leaf_stage.md`; it does not occur on this data) does no harm here: all its leaves use the options of its first block (`count/leaf_stage.py:79-80`), and these are one of the sets.
- The function `single` is the tested rounding of `checked_single.single`, and it stands also in `cells/charges.py`. *Caller: lines 189-192.*
- Powers and `hypot` give the same bits in the process of the rerun and in the processes that make the leaves. For `hypot` with the same C library: *specification*, `Audit/Common/Assumptions.md`, section 8, L10 (source of the GNU C library). For the powers only if also both processors have FMA and AVX2: *Fact of the certified run: one container image, so one C library, and all machines have the same model of processor, with FMA and AVX2; for another run look at it again* (`Assumptions.md`, section 8, L10; [Sources.md](../Common/Sources.md#l10)). No line tests this. Conclusion 2 rests on it, and so does every use of 6 to 9 for the leaves.
- ε_a and the bounds of the cell are doubles; the cell has no classes and at most one long part. *Test for the first: `cells/charges.py:123-130`.* *Data check: `checks/clauses.py:917-923`; also `count/models_check.py:128` for the classes and `models/stage.py:236` for the long part.*

**Concludes.** Outputs: the returned record (s, g, z, N) of this cell. Changed: the global record (set back at the start, line 106); in S the box and the bounds of this cell and ε_a, which are replaced by the same numbers of the class `Followed`; the tables of free numbers, harmonics and weights in S.

If the call returns, then:

1. *What the record contains.* It contains every product, quotient and square of the calls in this table, except those listed under 5. Here J is the bound for n on the cell, J′ the largest |n′| of a harmonic, and "top" the last block of the cell.

| what the leaves compute | where | how the rerun makes it |
|---|---|---|
| constants of the fields | `cells/leaf_data.py:86`, `cells/suprema_stage.py:84` | calls `field_constants`, 117 |
| length ell | `cells/leaf_data.py:255`, `cells/suprema_stage.py:69-70` | repeats the formula, 119 |
| lengths η, η_low | `cells/leaf_data.py:120-130` | repeats the formula, 129-136 |
| terms of the three sums y | `cells/leaf_data.py:142-145` | repeats each term, with η and with η_low, 137-140 |
| charges for shifts beyond top | `cells/leaf_data.py:363-368`, `cells/suprema_stage.py:76-78` | repeats each term, 141-146 |
| charges of deactivated modes | `cells/global_leaf.py:86`, `cells/global_leaf.py:95`, `cells/suprema_stage.py:88` | calls `deactivated_charges`, 147-148 |
| budgets for the default weights | `cells/leaf_data.py:332` | calls `tail_budgets` for 0 ≤ n ≤ J, 149-152 |
| row weight τ | `cells/leaf_data.py:322`, `cells/leaf_data.py:381`, `cells/leaf_data.py:440`, `cells/leaf_data.py:464` | repeats the product, 157 and 166 |
| budgets and charges of a mode | `cells/leaf_data.py:321` | calls `mode_charges` for \|n\| ≤ J, 0 ≤ l ≤ top, 166 |
| weights of a band mode | `cells/leaf_data.py:271-272` | calls `band_charges` and `band_weights` for J < \|n\| ≤ J+J′, 0 ≤ l ≤ top, 170 |

2. *Same numbers.* The doubles are those of the leaves, with one exception: Python's `sum` may add followed numbers in another way than plain ones. This touches only η, η_low, the terms of the sums y that contain them, and the seventh charge `ups` (`cells/charges.py:347`). These numbers of the leaves and of the rerun agree up to a factor 1 + θ with |θ| ≤ 2⁻²¹. The sum of the shares (`cells/budgets.py:89`) is also formed in the two ways, but it is only compared with 1+10⁻¹⁵ and enters no result; the sums at `cells/charges.py:256-257` have at most one term.
3. *Blocks l < 0.* They need no rerun. The weights at (−n, −l) are those at (n, l) (`cells/leaf_setup.py:213-214`), and all other inputs depend on |l|, |n| and |2l′ − n| only.
4. *Tests on the way.* Each mode with |n| ≤ J has budgets, and `ups` > 0 if the largest |2l′ − n| over the run of l is not 0 (167). For a band mode it is not tested that weights exist; the leaves test it themselves (`cells/leaf_data.py:276`).
5. *Not in the record*, and why no caller needs it:
   - Products of plain doubles inside `free_numbers` (`cells/charges.py:186, 189, 195, 213`) and at line 130. They lead to free numbers. (The rest of `cells/charges.py:195, 198-199, 215` is recorded.) Any positive value is allowed, and the value used is tested by `checked_single.single`.
   - Products of plain constants and integers, such as 2π·ν and 0.02·k₋² at `cells/charges.py:298, 324, 325, 330`, and 3/√8 at line 121. They are 0 because ν = 0, or at least 0.02. On an axis cell also ½·1 (`cells/budgets.py:101`). At line 150 there is one product of fractions; it is exact.
   - Products and quotients of plain numbers with a plain factor or numerator 0. They occur because an absent bound, a weight that belongs to a bound 0, and the 0 in a maximum are plain zeros. They arise at `cells/charges.py:181-182, 194, 280, 299, 303-305` and in the maxima of `cells/budgets.py`; the products are at `cells/charges.py:45, 50, 71-73, 195, 327, 329, 345-346, 373, 375, 403, 405` and `cells/budgets.py:20, 86, 92, 142`. The other number is a finite constant, so the result is exactly 0.
   - The last factor on a whole sum: 1+9008u at `cells/leaf_data.py:145` and `cells/leaf_data.py:368`, 1+8u at `cells/leaf_data.py:152`. The rerun puts these factors on each term. A sum of at most 32 numbers ≥ 0 (`cells/suprema.py:117`) lies between its largest term and 33 times this term. In the same way the leaves form j/υ₀ for j shifts, the rerun 1/υ₀.
   - The NumPy products with factors next to 1 at `cells/charges.py:399-406`, `cells/suprema_stage.py:82` and `cells/suprema_stage.py:89`. The other factor is a sum of numbers ≥ 0. Each is a noted number or a bound from the data, and such a bound is 0 or at least 10⁻¹⁰⁰ (`cells/charges.py:129-130`).
   - The share β of a shift (`cells/leaf_data.py:88-89`). It is tested as a fraction at `assembly/index_checks.py:960-962`.
   - The factor υ of a pair of blocks (`cells/leaf_data.py:180-184`). No certified run reads it (page `cells/leaf_data.md`, last table).
   - The numbers for the closing matrices (`cells/leaf_data.py:223-240`, `cells/leaf_data.py:294`, `cells/closing.py:35-51`). They are proposals.
   - Sums and differences. They lose nothing below 2⁻¹⁰²². An infinite sum shows in the next product.

**What a passed test gives.** Call the record *good* if the test of `merged` holds, and *very good* if also 10⁻¹⁰⁰ ≤ s and g ≤ 10¹⁰⁰. The second is the clause `checks/side_conditions.py:616-622`, demanded at `checks/side_conditions.py:736-738`. That stage runs after `final`, so "very good" holds only in a run in which it has passed too. For the leaves both are later tests. They count, for these reasons:
- *The end needs them.* `final` reads the stage `underflow` (`final.py:805-807`), and PASS is printed only after `side_conditions` (`driver/run.py:270-282`).
- *They test the same numbers.* This is conclusion 2.
- *No circle.* The rerun reads the options, the weight table, the boxes and the error bounds, which are data, and the suprema of the cells (the stored `constants`, not the charges of the same stage). None of them is made with the help of the record: the suprema pay for their own lost small numbers (page `cells/suprema.md`).

For all cells:

6. Good: each noted product, quotient or square r is finite. It is 0 only if a factor, the numerator or the base is 0. Otherwise 2⁻¹⁰²² ≤ |r| ≤ g < RN(10³⁰⁰), and products and quotients satisfy |r − exact| ≤ u|r|, where an integer or fraction as operand means the double next to it. All operands of these operations are finite, except perhaps a divisor under a numerator 0. For the leaves: their products with η and η_low, and `ups`, are not the noted numbers themselves. They are covered if the record is very good: then they lie between 0.9·10⁻¹⁰⁰ and 1.1·10¹⁰⁰ or are 0, so nothing is lost there either.
7. Good: each budget β_s, β_v, λ_s, λ_v is 0 or lies between 2⁻¹⁰²² and 3·10³⁰⁰. Very good: 0 or between 10⁻¹⁰⁰ and 3·10¹⁰⁰.
8. Very good: each weight Λ_s of a band mode is larger than 10⁻¹¹⁶ and smaller than 10¹¹². This holds although Λ_s is a difference, which the record does not contain. The lowered numbers of `cells/leaf_data.py:299-310` are minima of such numbers, so 7 and 8 hold for them too.
9. Very good: for each band mode r₂ < 1.1·10⁵⁰ and r_low·Λ_s·(|k|−1)² < 10²⁰¹, with r_low = r₁, or 1 on an axis cell. So the factors c₁ = 5/(4r_low·θ_B·Λ_s·w_s) and c₃ = 5/(4r_low·θ_B·Λ_s·(|k|−1)²·w_v) of `_xk_diagonal` (`cells/cell_form.py:770-787`) are above 10⁻²⁰¹, since θ_B < 1 (data check `checks/mode_rule.py:61`) and 0 < w_s, w_v < 1 (made > 0 at `cells/cell_form.py:749`; sum tested at `cells/cell_form.py:764`). That is far above the 2⁻¹⁰²³ which that function needs (page `cells/cell_form.md`).

**Computes.** No new formula. The repeated formulas were compared with the lines named in the table, term by term and in the order of the operations; they agree. No line of the program makes this comparison. A mode is skipped if a mode with the same key was done (162). For |n| ≤ J the key holds n, the five weights as fractions, the run of l, the nominal row weight, and whether l is at most l_b and at most the bound for the low shares. For |n| > J it holds n, the weights and whether l ≤ l_b. Nothing else of l enters the calls, so equal keys give equal operations.

**Why.** *7.* A budget is a noted product, or the sum of two numbers ≥ 0, each noted or 0 (`cells/budgets.py:92, 102-105`). *8.* For band modes |n| ≥ 1, and k = nm with m = 19 (`checks/clauses.py:345-349`), so |k| ≥ 2 and Λ_s = RN(D − p), where D = RN(gain − cost), p = RN(γ·RN(|gain|+|cost|)) and γ = RN(10⁻¹¹) (`cells/budgets.py:35-37, 145`). The product p is noted. Λ_s > 0 gives D > p ≥ 0, so |gain|+|cost| > 0, hence 10⁻¹⁰⁰ ≤ p ≤ 10¹⁰⁰. With 2ᵉ ≤ p < 2ᵉ⁺¹ both D and p are multiples of 2ᵉ⁻⁵², so Λ_s ≥ 2ᵉ⁻⁵² > u·p > 10⁻¹¹⁶. And Λ_s ≤ D ≤ RN(|gain|+|cost|) ≤ 1.01·10¹¹p < 10¹¹². *9.* The square r₂² is noted for each band mode (`cells/budgets.py:139`), so r₂ < 1.1·10⁵⁰, and r_low ≤ max(r₂, 1). The loop at line 155 goes through every n up to J+J′ and keeps at least one key for each n in memory (164). So there are fewer than 10¹⁵ values of n (*memory: 8 bytes for each would be 8·10¹⁵ bytes*), and |k| = 19|n| < 10¹⁹. With 8 the product is below 1.1·10⁵⁰·10¹¹²·10³⁸ < 10²⁰¹.

*1 and 5, which operations are recorded.* By the contracts of the four methods an operation is recorded exactly if one of its two operands is followed; for a square, if the base is.
- *Followed at the start:* the box (110), all bounds of the cell (112), ε_a (113), the constants and suprema (115), the factor of the cell (118), β and υ₀ (141), the shares (127), the lowered weights (101), and each number that the tested `single` returns (180).
- *Handed on:* products, quotients, squares, sums, differences, negatives and absolute values with a followed operand are followed. `max`, `min`, `top` and `low` return one of their arguments. `sum` starts with the integer 0 and adds, so for a list that is not empty it returns a followed number.
- So an operation is not recorded only if both operands are constants, integers, fractions, options, the plain factor of the cell (`cells/charges.py:186`), results of such operations, or a plain 0 that stands for something absent. The lines of the functions named in the table were gone through; these operations are the first three items of 5. The fourth item is a factor that the rerun puts on the terms. The fifth is in NumPy, where the followed numbers have become an array of plain doubles. The others are formulas that the rerun does not repeat.
- *As a check, not as proof:* the writer and the second reader each ran this file with the functions of `cells/budgets.py` and `cells/charges.py` on invented numbers and looked at both operands of each `*`, `/` and `**`. The second reader had 32 cells: on the axis or not, with a long part or not, with bounds for the holds or not, with e_W = e_Ω = 0 or not, with bounds for the tail or not. Each operation without a followed operand was one of those in 5. (The products 2·0 at `cells/charges.py:373, 375, 403, 405` were found in this way; they occur if e_W = e_Ω = 0.) In the writer's run the budgets and charges had the same bits as with plain numbers.

*1, no call is missing.* A mode of a leaf has |n| ≤ J and |l| ≤ top. A band mode is (n' ± a, L ± d) with |n'| ≤ J and a harmonic (a, d), it is resolved, and the modes with |n| ≤ J are taken out (`cells/leaf_data.py:391-398`). So J < |n| ≤ J+J'. The other blocks that are looked at for the minima are resolved as well (`cells/leaf_data.py:299-307`). With 3 the loops 154-155 contain all of them. The default budgets depend on n only through |n·m| (`cells/budgets.py:75-76`), so 0 ≤ n ≤ J is enough at 151.

*A skipped mode* (162) has the key of an earlier one. In `mode_charges` l enters through the weights, the run of l, |l| ≤ l_b, the shares and the nominal row weight; in the call for a band mode through the weights and |l| ≤ l_b, since `band_charges` passes ν = 0 and τ = 0 (`cells/charges.py:367`). All these are in the key, and n is. So the operations and the operands are the same, and the record would only get the same values again. The product at 157 is made before the test, for every l.

*Equal powers, for another run.* If the powers differed in the last bits, the numbers of the leaf would be other numbers than the noted ones. The limits 10⁻¹⁰⁰ and 10¹⁰⁰ are far from the ends of the range, so no way is seen in which this could matter; but a noted number can contain a difference such as the room, so this is not proved.

*2.* The arguments are the same (table and Assumes), and the operations and their order are the same (Computes). Each method of `Followed` gives the double of the plain operation, a power or `hypot` gives the same bits in both processes (Assumes), `single` gives that of `binary32`, and a comparison of followed numbers is that of the doubles. So by induction all doubles agree, except behind a `sum` of two or more doubles. There are three such sums.
- *η* (133). Let the leaf add m ≤ 32 numbers ≥ 0 by the `sum` for plain doubles, with relative error ≤ (m+10)u (*specification: `Assumptions.md`, section 8, L10; documents and source of Python 3.13*). The rerun adds them one after the other, with error ≤ (m−1)u up to a factor 1+10⁻¹⁰. The two sums differ by a factor within 1 ± 74u, and after a product, a sum with 10⁻³⁰⁰ and a quotient on both sides by one within 1 ± 81u. A minimum or maximum with the same other number does not enlarge this. Rounding to single precision moves each by at most a factor 1 ± 2⁻²⁴; the result is above 10⁻³⁰ (`checked_single.single`), so it has its full 24 digits. Together: within 1 ± 2⁻²². Two more products or quotients on each side leave this below 2⁻²¹.
- *`ups`*: at most four numbers > 0, so the sums differ by at most 14u + 3u, and with the rounding of the factor and of the addition in `upward` by less than 25u, relatively.
- *The shares* are only compared, by 2 above.

*3.* Let l < 0. The weights at (n, l) are those at (−n, −l). The run of l is the negative of the run of −l, so max |2l'−n| is the same. The other uses are |l| ≤ l_b, |l| in the shares and the row weight, |n| and |n·m|. So the operations are those for (−n, −l), and this mode is in the loops.

*4* is the test 167; if it fails, the call does not return. If no budgets exist, the first part of the test is false.

*5, the products behind a sum.* Let X be a sum of at most 32 numbers ≥ 0, formed with relative error ≤ 42u, and t the largest of them. Then (1−42u)t ≤ X ≤ 32(1+42u)t. If t = 0, all is 0. Otherwise t is in the record (lines 139, 145, and the calls 147-148), or t is a bound from the data, ≥ 10⁻¹⁰⁰. (At `cells/leaf_data.py:368` the sum has one more number, the charge of the mode from `mode_charges`. It is 0, or a recorded number plus 10⁻³⁰⁰ by `cells/charges.py:45`. There are at most 16 shifts d > 0, so the sum still has fewer than 32 numbers.) With a good record 2⁻¹⁰²² ≤ X·(1+9008u) ≤ 33·1.01·RN(10³⁰⁰), and this is far below 2¹⁰²⁴. So these products lose nothing. The factors 1+8u at `cells/leaf_data.py:152` and those in NumPy make a number ≥ 2⁻¹⁰²² only larger, by a factor below 1.01. The number j of shifts beyond the last block is ≤ 32, and 1/υ₀ is recorded, so j/υ₀ lies between this and 33 times this.

*6.* Good means z = 0, s ≥ 2⁻¹⁰²² and g < RN(10³⁰⁰) (`merged`). By the statement of `_note` each noted number is finite, is 0 only from an operand 0 (factor, numerator, base), and otherwise lies between s and g. *The operands are finite.* An operand that is ±∞ or "not a number" makes a product or a square ±∞ or "not a number", and so does such a numerator; then g = +∞. A divisor "not a number" does the same. A divisor ±∞ under a numerator ≠ 0 gives 0 with the flag, so z > 0. What is left is 0/±∞ = 0. A divisor 0 stops Python. Now conclusion 2 of `Followed.__mul__` and conclusion 3 of `Followed.__truediv__` give the error bound. *η and `ups`:* a factor 1 ± 2⁻²¹ on a number between 10⁻¹⁰⁰ and 10¹⁰⁰. ∎

*The hypotheses of the Lean theorems.* Four theorems ask `FloatExpr.InRange` of formulas: `CellBlock.yg.contract` (`Audit/cells/leaf_data.lean`), and `RemainderCharges.band_charges.contract`, `.deactivated_charges.contract` and `.mode_charges.contract` (`Audit/cells/charges.lean`). `InRange` asks of each product, quotient, square and power on the way: finite, below 10³⁰⁰, 0 only if a factor, the numerator or the base is 0, and otherwise at least 2⁻¹⁰²². This is *good* (6), operation by operation. It also asks that each sum and difference is finite. The last three theorems ask the same of the five sums of `long_harmonic_terms` (`longHInRange`). The claim below is for the calls that make the leaves.

*Products, quotients, squares.* A script (not part of the program) read the formulas of `Support/NSOrbit/Statements/Rnd3aDefsA.lean` and the three sums of `Audit/cells/charges.lean`, evaluated them, ran `free_numbers`, `mode_charges`, `band_charges` and `deactivated_charges` with followed numbers on the same invented data (4000 sets), and compared the operations with their operands bit for bit. The results of the Lean formulas of `mode_charges` and `band_charges` were bit for bit those of the program. Each operation of the Lean formulas was (a) noted by the rerun, or (b) made of literals only (such as 2πν), or (c) had an exact 0 as factor or numerator. None was left. In (b) and (c) the demand holds by itself. For `yg` the lines :137-140 were run as they stand; each operation in a term of `ygSums` was noted. Two things are not noted with the same operands: the terms with the leaf's own η, which differs from that of the rerun by at most 2⁻²¹ (2 and 6), and the last factor on each of the three sums (5). The script compares the two lists on invented data. That they agree for all data is the reading in *which operations are recorded* above.

*Sums and differences.* Take a very good record (a later test, as for 6 to 9). Then each noted number is at most 10¹⁰⁰. The other numbers in these formulas are: literals; bounds of the cell and ε_a, at most 10¹⁰⁰ (`cells/charges.py:123-130, 143-145`); free numbers, numbers of single precision and finite (section `checked_single.single`; also a hypothesis of the theorems), so below 3.5·10³⁸; ν = max|2l′ − n|, a whole number far below 10¹⁹ (*memory*: the loops at lines 154-170 go through every n and l); the suprema σ, γ of a shift, each 0 or a factor of a noted product, so at most about 10¹⁰⁰; the five weights w of a mode, for which the rerun notes 10⁻¹⁵·|w| (`_lowered`, :101), so |w| ≤ 1.1·10¹¹⁵. With at most one long part (data check, *Assumes*) each sum in these formulas has fewer than 100 summands, each at most about 10¹¹⁵ in modulus; `yg` has at most 32 terms. So each sum and difference is below 10¹¹⁸, hence finite. ∎

**Used by.** `underflow_summary`, line 192. The pages `cells/charges.md`, `cells/leaf_data.md` and `cells/leaf_setup.md` name the rerun as supplier. `_xk_diagonal` in `cells/cell_form.py:783-787` divides by budgets and by weights of band modes; it needs the upper limits in 7 to 9.

**Open.** Nothing.

## `checked_single.single` (lines 176-180)

**Assumes.** The inner rounding is that of `cells/charges.py:38-40`: v to the nearest number in single precision. *Caller: `underflow_summary`, lines 188-189, takes it from `cells/charges.py` before it puts the tested one in its place.*

**Concludes.** One output r, a double of the class `Followed`. The record is not changed. If the call returns:
1. r is the same double that `binary32` (`cells/leaf_setup.py:24-26`) and `single` (`cells/charges.py:38-40`) give for v.
2. r = 0 if and only if v = 0. Otherwise |r| > 10⁻³⁰.
3. v is not "not a number".

**An infinite r is not refused**: a double v with |v| ≥ 2¹²⁸ − 2¹⁰³ gives r = ±∞, and the test passes. The callers get finiteness in another way:
- ell, η, L, υ, υ_f, γ_o, β₁, β₂, β₃ are factors of noted products (`cells/budgets.py:85`, line 139, `cells/charges.py:338`, `cells/charges.py:327-330`, `cells/charges.py:344-346`). A product with ∞ is ±∞ or "not a number", and both set g = +∞. So a good record means that they are finite.
- υ_b stands in the quotient 1/υ_b (`cells/charges.py:347`) for l = 0. If υ_b = ∞, this is 0 from the numerator 1, and z grows.
- τ as the leaves use it is made a fraction and compared with an upper limit at `assembly/index_checks.py:1078`; ∞ is not a fraction, and Python stops. The nominal τ is at most 200, since the factor of the cell is at most 1 (`count/count.py:143`, demanded at `count/count.py:235`) and the largest constant is 200 (`cells/closing.py:10`).
- γ_D is the constant 0.01 (`cells/charges.py:89`). υ_perp and γ_T are 0 in a passing run (page `cells/charges.md`).

**Computes.** The rounding, then the comparison "r is 0 exactly if v is 0" and the comparison of |r| with the double next to 10⁻³⁰, which is slightly larger than 10⁻³⁰.

**Why.** If v is "not a number", so is r. Then "r = 0" and "|r| > 10⁻³⁰" are both false, and the test fails.

**In Lean.** `checks.underflow.checked_single.single.contract` (`checks/underflow.lean`) proves conclusions 1 to 3, with "a nonzero r is +∞, −∞ or of size above 10⁻³⁰" in 2. The rounding to single precision is that of `ArithModel`. `exists_result` shows that 0 and 1 pass, and that 2²⁰⁰ passes with r = +∞. Not in Lean: that the inner rounding is this one (Assumes), the record, and the arguments of the callers for finiteness.

**Used by.** Lines 119, 133, 157, 166. In place of `single`: `cells/charges.py:188-221`, `cells/charges.py:303`, `cells/charges.py:326`.

**Open.** Nothing.

## `underflow_summary` (lines 184-197)

**Assumes.**
- The list of cells is not empty. *Test: for an empty list the minimum at line 195 stops with an error.*
- S is not used by others afterwards. *Caller: `checks/underflow_stage.py:27-29` makes S for this call and drops it. The reader makes a new table of cells at each call (`data/read.py:826-836`).*
- The contract of `cell_range` for each cell. *Its assumptions are supplied there.*

**Concludes.** Outputs: a dictionary with the number of different cells, s = the smallest of all s, the cell where it occurs, g = the largest of all g, the sum of the z, and the sum of the N. Changed: S and the record as in `cell_range`; and for the duration of the call the function `single` in `cells/charges.py`. It is put back at line 194 also if a test fails.

If the call returns, gradual underflow was seen in this process (186-187), and `cell_range` returned for each cell of the list. The statement of `_note` holds for the joined record: if z = 0 and g < ∞, all noted values of all cells of the list are finite, are 0 only from an operand 0, and otherwise lie between s and g.

A failed test or an error in one cell stops the unit; no summary is stored.

**Computes.** Minimum, maximum, sums of integers. No rounding.

**Why.** s and g are never "not a number" (`_note`), so minimum and maximum are those of the real numbers and ∞. The sum of the z is 0 only if each z is 0.

**Used by.** `checks/underflow_stage.py:29`.

**Open.** Nothing.

## `merged` (lines 200-208)

**Assumes.**
- The parts are the summaries of all parts of the cells for one set of options, each once. *Caller: `checks/underflow_stage.py:37` reads the parts 0 to 7. Part i has the cells number i, i+8, i+16, ... of the sorted list (`checks/underflow_stage.py:28`), so the parts are disjoint and together are all cells.*
- s and g are read back exactly. *Caller: `checks/underflow_stage.py:9-14` writes and reads them as hexadecimal text; +∞ is possible.*
- The second argument is the number of all cells. *Caller: `checks/underflow_stage.py:38`.*

**Concludes.** One output: the joined summary, made as in `underflow_summary`, with an entry "passed". Nothing else is changed. "Passed" is true if and only if s ≥ 2⁻¹⁰²², z = 0, g < RN(10³⁰⁰), and the numbers of cells add up to the number of all cells. RN(10³⁰⁰) is slightly larger than 10³⁰⁰.

So "passed" means that the record of all cells is good in the sense of section `cell_range`, conclusions 6 and 7. It does not mean very good. The clause at `checks/side_conditions.py:616-622` tests this on the stored s and g, in fractions, for each set of options.

A record without any noted value would pass, as s = +∞. The clause refuses it, since +∞ is not a fraction. It cannot occur, since `cell_range` calls `mode_charges` for each cell.

**Computes.** Minimum, maximum, sums of integers, four comparisons. No rounding.

**Why.** Comparisons with "not a number" are false, so such an entry could not pass.

**Used by.** `checks/underflow_stage.py:38`. "Passed" for each set of options is demanded at `checks/underflow_stage.py:42`, and for the stage by `final.py:157-162`. The function `merged` in `cells/block_leaves.py` is another one.

**Open.** Nothing.

## Other functions

| function | lines | class | remark |
|---|---|---|---|
| `_bits` | 26-27 | part of `gradual_underflow` | the 64 bits of a double |
| `_double` | 30-31 | part of `gradual_underflow` | the double with given 64 bits |
| `Followed.__add__` | 69-70 | part of `cell_range` | the same double as the plain sum, followed; not recorded. Line 72 uses it also for a plain number on the left |
| `Followed.__sub__` | 74-75 | part of `cell_range` | the same for a difference |
| `Followed.__rsub__` | 77-78 | part of `cell_range` | the same for a plain number minus a followed one |
| `Followed.__neg__` | 80-81 | part of `cell_range` | the negative, followed; exact |
| `Followed.__abs__` | 83-84 | part of `cell_range` | the absolute value, followed; exact |
| `cell_range.shares` | 125-127 | part of `cell_range` | the shares for block l, followed; the same choice as `cells/leaf_data.py:314-316`. Line 152 asks with l = 99 for the shares of the high blocks; this is right if the bound for low blocks is below 99, and only a proposal depends on it |
| `cell_range.length` | 129-133 | part of `cell_range` | the formula for η, or for η_low if its argument is true |
| `checked_single` | 174-181 | part of `underflow_summary` | makes the function `checked_single.single` from a given rounding |
