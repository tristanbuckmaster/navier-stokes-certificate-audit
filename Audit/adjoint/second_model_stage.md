# adjoint/second_model_stage.py

The stage `second_model`, with one unit. It reads the centre W₀ (data name `state`) and the second model W^s (data name `surrogate`), hands both to `adjoint/second_model.py`, and stores the eight bounds for d = W₀ − W^s as exact fractions.
Two of them, `d_grad` and `d_0`, go to `final.py:105, 546-549`. `defect/ranges.py:312-316` tests the size of all eight.
This file rounds one number, w₀, and no bound that is used later contains it. It has a page because `adjoint/second_model.md` names its lines as suppliers.
Read a second time on 29 December 2026: every section against the source, the arguments done again, the suppliers and the readers of the results at their lines. One sentence in Why 4 was too narrow and is corrected. Not checked: the proofs on the page `adjoint/second_model.md` and on the other pages named as suppliers, and the data. Only the text of the double 39/50 was tried in Python.

**Notation.** `:25` is a line of the file named last before it in the same item, or else of this file. No range monitor runs in this stage.

## `run` (lines 13-19)

**Assumes.**
- `half_domain` gives the two stored fields. *Contract, page `data/read.md`.* `without_pressure` leaves out exactly the families of the pressure. *Contract, page `adjoint/adjoint_stage.md`.*
- `field_on_card` makes a new object for each family, and no coefficient of it is on the card yet. *Contracts of `field_on_card` and `ScalarFamily.from_entry`, conclusion 5, page `orbit/families.md`.*
- `ctx.params` has w₀ as an exact fraction. *Contract of `Data._parameters`, page `data/read.md`.* w₀ > 0. *Later test: `adjoint/adjoint_stage.py:80-82`, in the stage `adjoint`, for the same parameter. Also `final.py:517`, for the w₀ of the count, which `final.py:218` compares with the parameter.*
- The contract of `second_model_distance` (page `adjoint/second_model.md`). *The matrix products that it needs are switched on by the driver (`driver/stages.py:71`), not in this file.*

**Concludes.** Nothing is returned. If the call returns:
1. The switch for the low parts of balls was turned on before the first ball was computed. *It only selects one of two kinds of kernels, and both enclose; no bound rests on it.*
2. `second_model_distance` got W₀ and W^s, both without pressure and both newly made. The two fields share no family object, and nothing of either was on the card. So the change of sign in `difference` changes W^s only, and it reaches the card.
3. It got w₀ as the text of a decimal number w with |w − w₀| ≤ 2.01u·w₀ (for w₀ ≥ 2⁻¹⁰²²). For w₀ = 39/50 the text is 0.78, so w = w₀. *That w₀ = 39/50 is demanded by the later clause `checks/clauses.py:334`.* Only `eps` and `eps_half` use w, and no later stage uses these two as bounds.
4. The store has eight fractions, each exactly the value of the decimal text that `second_model_distance` returned. **All eight are finite.** So the table under "Concludes" there holds for them: each is an upper bound, not only if "the text is a number".

**Computes.** w₀ is rounded to the nearest double, and this double is written as its shortest decimal text. The eight texts are read as exact fractions; nothing is rounded there.

**Why.** *1.* `prepare_process` stands at :14, before everything else. *2.* :16 and :17 each make a new field from its own file. `from_entry` makes one new object for each family, with an empty store for the card. Between :17 and :18 nothing reads a cell. `difference` puts a new array in the place of the old values (`adjoint/second_model.py:63`), so also the arrays that were read stay as they are. *3.* The double errs by at most u·w₀, its shortest text by at most u times the double. *4.* A text "inf" or "nan" is no fraction: Python raises an error at :19, before anything is stored, and the stage has no result. Every other text is a finite decimal number, and the fraction takes its exact value. The sums per cell and the supremum have tests of their own (`adjoint/second_model.py:195, 219`). For what comes after the sums per cell, :19 is the only test in this stage: the sums of squares and the roots (`adjoint/second_model.py:198-207`), and the product with 1+10⁻¹⁴ in `_upper_decimal`. ∎

**Used by.** The driver (`driver/worker.py:376`; `driver/stages.py:71`); the stored fractions by `merge` (:23). On the conclusions rely:
- 2: `difference` and `second_model_distance`;
- 4: `_upper_decimal`, `final.py:546-549`, and `recorded_numbers` on the page `defect/ranges.md`, which reads fractions written as p/q or p.

**Open.** Nothing.

## `merge` (lines 22-24)

Exact. It returns the eight stored fractions unchanged, as texts p/q (or p, if the number is whole), and the entry `passed` = true. Assumed: the unit is done and its file is the one that was written, *contract of `Store.get`, page `driver/store.md`; test `driver/run.py:251-252`*. **The word `passed` is a constant.** It says only that `run` has ended without a failed test and without an error; no number is tested here. `final.py:158` demands it. **Used by.** The driver (`driver/worker.py:393`); the summary is read by `final.py:105` and `defect/ranges.py:312-316`. **Open.** Nothing.

## Other functions

| function | lines | what it is |
|---|---|---|
| `units` | 9-10 | glue: the one name of the unit |

No function of this file is a proposal, and each one is called.
