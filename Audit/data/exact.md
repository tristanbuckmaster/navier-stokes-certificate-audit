# data/exact.py

This file turns the text of a number in the data files into the number, and back. The numbers that stand as text in the parameter files and in the descriptions of the fields go through it. In the other JSON files `decode` (`data/read.py:691-703`) reads a hexadecimal text itself, with the same pattern and the same `float.fromhex`, so conclusions 1 to 3 of `double_value` hold there too; only its fractions p/q come here. The arrays of coefficients do not; they are files of NumPy (`data/read.py:217, 707`).
It rounds nothing, except a hexadecimal text with more than 53 binary digits; see `double_value`.
A line number without a file belongs to this file. The branches were tried on a few texts in Python on 29 December 2026.
Read a second time on 29 December 2026: every section against the source, all callers by a search, the examples tried again in Python 3.13. Two sentences were made more exact (the texts that `decode` reads, and what "too large" means). Not checked: the Python documents were not opened again, and the data were not searched for texts with too many digits.

## `double_value` (lines 14-17)

**Assumes.** Python's `float.fromhex` gives the double that the text names, and the nearest double if the text has too many digits. *Specification: Python documents for the first part. For "nearest": source of Python 3.13.5; nothing rests on it, see below.*

**Concludes.** One output, a double. If the call returns, the argument was a text of the form ±0x…p…, or "inf" or "nan", with or without sign (*test* :16). The letters x, p and the two words must be small.
1. If the text names a double exactly, the output is this double. This is so for every text that Python's `hex` has written.
2. A text with more digits than a double can hold is rounded **without a message**. For example 0x1.00000000000008p+0, which is 1+2⁻⁵³, becomes 1. A text whose modulus is at most half the smallest double η becomes 0 (0x1p-1075); between η/2 and η it becomes η (0x1.8p-1075).
3. **Infinity and "not a number" pass.** Who needs a finite number must test it. A finite text that is too large, that is, one that would round beyond the largest double, stops the call with an error. A text only a little above the largest double becomes this double without a message (0x1.fffffffffffff7p+1023).

*Why 2 does no harm.* The program never sees the text again. "The number in the data" means the double that is read (page `data/read.md`, first part). All processes read the same double from the same text. So this is a rule about what the data mean, not an error of a calculation. It was not checked whether the data contain such a text.

**Computes.** The double with the given digits and exponent.

**Why.** The pattern :11 must fit the whole text. ∎

**Used by.** `doubles`; `rational_value` (:41); `data/read.py:204-205, 210`. Pages `data/read.md` (which names the tests for finite numbers), `defect/reader_check.md`, `checks/data_conditions.md`.

**Open.** Nothing.

## `doubles` (lines 20-22)

Exact. The list of `double_value` for each entry, in the same order, with the same three conclusions. Finiteness and order of the numbers are not tested here. **Used by.** `data/read.py:112-113, 185-187, 785, 1166-1167`. **Open.** Nothing.

## `rational_text` (lines 25-28)

Exact. The text "p/q" of a number, in lowest terms with q > 0. For a double it is the exact value of the double (`Fraction(x)`, not the short decimal text). Infinity and "not a number" stop the call with an error. `rational_value` gives the same number back. **Used by.** `bounds/second_model_summary.py:50`. **Open.** Nothing.

## `rational_value` (lines 31-42)

**Assumes.** `Fraction` of a whole number, of a finite double, or of a text "p/q" or a decimal text is exactly the number that stands there. *Specification: Python documents; `Audit/Common/Assumptions.md`, section 6.*

**Concludes.** One output, a fraction, **always finite**. The argument is not changed.

| given | result |
|---|---|
| whole number, finite double | its exact value |
| text that begins with 0x, after blanks and at most one sign | the exact value of the double that `double_value` gives. More than 53 digits: see there |
| other text: "p/q", decimal, with exponent | exactly the number that is written. "0.1" gives 1/10, not the double next to it |
| infinity, "not a number", as a double or as a text | error (*test* :36; for texts the fraction type refuses them) |
| truth value, nothing, list, fraction, whole number or 32-bit number of NumPy | error (:33-34, :38) |

So there is no rounding and no silent default. The error is a failed `require` or an error of Python; in both cases the call returns nothing.

**Computes.** Nothing with rounding.

**Why.** *Infinity.* For numbers :36 refuses it, and "not a number" fails in s = s. A text "inf" or "nan" does not begin with 0x, so it goes to `Fraction`, which raises an error. A text that begins with 0x is never "inf" or "nan", and a finite text that is too large raises an error in `double_value`. ∎

**Used by.** `final.py:33` (`exact`), `defect/ranges.py:23` (`read_exact`), `data/format.py:168-189`, `data/read.py:702, 748, 772-773, 1139-1171`. A fraction is refused here; `final.py:33` lets it pass by itself. At `data/read.py:772` the fraction is turned into the nearest double afterwards (page `data/read.md`, `Data.orbit_parameters`).

**Open.** Nothing.

## Other functions

| function | lines | what it is |
|---|---|---|
| `double_nearest` | 45-47 | never called (searched). It would round to nearest |
