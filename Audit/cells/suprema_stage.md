# cells/suprema_stage.py

This stage computes for every cell the upper bounds of the model fields (`cells/suprema.py`), on all cards in parallel. From them it makes a table of *charges*.
Each cell K has a last resolved block. For the blocks l beyond it no matrix is made. There the errors and the couplings of the cell must be paid by the weights themselves, and the charges say how much is paid.
Two results are stored: `cell_constants`, read by all cells (`cells/leaf_setup.py:384-394`), and `deactivated_charges`, read by `weights/stage.py:24`, `exterior/stage.py:28` and `checks/clauses.py:428, 505`.

## `charges_table` (lines 59-90)

**Notation.** For a cell with r₁ ≤ r ≤ r₂: ℓ is its free length. For each shift d > 0 of the model, S_d, G_d, W_d, O_d bound the part of the four fields with |l'| = d (strain, gradient of the vorticity, velocity, vorticity). κ_d is a number with κ_d² ≥ 7/2, or ≥ 9/2 if that part of the gradient has a trace. e_S, e_W, e_O, g, υ, L, H₀(n), …, H₃(n) are as on the page of `cells/charges.py`. β and Υ are two free positive numbers of the weight table. u = 2⁻⁵³.

**Assumes.**
- S_d, G_d, W_d, O_d, κ_d are finite and ≥ 0, and they are the bounds just named. *Caller: `run` hands on what `cell_suprema` returns (`cells/leaf_data.py:52-67`); its section concludes it. The parts by shift are switched on (line 52).*
- For each cell and each of the four fields, at most 16 shifts d > 0 have a bound that is not 0. *Test: `cells/suprema.py:117`, in the same computation (it counts only coefficients that are not 0).* So each of the three sums over d has at most 32 terms that are not 0, since it uses at most two fields.
- There are at most 100 shifts d > 0. *Data checks: |l| ≤ 100 for every label of a cell (`defect/ranges.py:80`, `models/stage.py:209-221`, `count/models_check.py`, which puts the labels of a model among those of the field), by reading.* No line of this file tests it. So a sum over d cannot overflow: each term is a sum of two products or quotients below about 10³⁰⁰ (the rerun).
- β, Υ > 0. *Data check: `checks/mode_rule.py:59`, demanded at `checks/mode_rule_stage.py:34`. That they are present: test line 101.*
- `constants` has exactly the cells of the mesh. *Test: line 111.*
- Q is the degree of the options, the same in all runs. *Caller: line 114; test `count/count.py:98-109`.*
- `deactivated_charges` returns d₁, d₂, d₃ that are finite, ≥ 0 and large enough for every integer n. *Contract on the page of `cells/charges.py`, for the argument None (line 88).*
- `field_constants` returns bounds for the true fields. *Contract on the same page.* The harmonics handed over are the labels of the model of the cell. *Caller: line 115.*
- No product or quotient of lines 76-79 underflows or overflows. *Test: `checks/underflow.py:141-146` forms the same terms again and `checks/underflow.py:206-207` demands their size; demanded at `checks/underflow_stage.py:42`.* The products of lines 82 and 89 are not looked at there. One factor is next to 1, so only a number at the edge of the range could suffer; the charges are 0 or far from it (page of `checks/underflow.py`).

**Concludes.** Four outputs. The object `remainder` may store some free numbers; nothing else changes.
1. *The list of the cells*, sorted. The other three outputs have this order.
2. *ℓ for each cell:* the 32-bit number next to (r₂−r₁)/2/√(Q(Q+1)). It is the same double as in the cells (`cells/leaf_data.py:255`) and in the free numbers (`cells/charges.py:188`). That it is > 0 and finite is tested by the readers (`weights/tail.py:268-269`, `exterior/labels.py:87`).
3. *Charges:* three finite numbers ≥ 0 for each cell. With sums over the shifts d > 0 they satisfy, **for every integer n**,
   - c₁ ≥ Σ_d (S_d/β + 2ΥW_d²) + e_S + 2υe_W² + H₀(n) + H₂(n);
   - c₂ ≥ Σ_d κ_dG_dℓ/(2β) + (g + H₁(n))·L;
   - c₃ ≥ Σ_d (κ_dG_d/(2βℓ) + 2ΥO_d²) + (g + H₁(n))/ℓ + 2υe_O² + H₃(n).
4. *The constants of the fields* of each cell, as `field_constants` returns them (among them λ, g₀, g₁).

A cell without shifts has first sums 0. The charge γ_D for the hold columns is **not** contained in c₂; line 88 drops it. It is needed only for |l| ≤ l_b. The one reader with such blocks takes it from the global leaf (`exterior/labels.py:82-88, 122-124`). The others use the charges only above the first level of the weights: `weights/tail.py:372, 384, 388-389`, and `plane/admissible_charge.py:58, 121, 130-131` only for l = l\*+1. And l_b is at most the first level (*test* `exterior/labels.py:142`).

The other half of each square (β times the bound, and 1/Υ) is charged to the resolved modes at `cells/leaf_data.py:360-368`, with the same β, Υ and ℓ.

**Computes.** The exact object is the right side of conclusion 3. The three sums over d are formed in doubles and multiplied by RN(UP²), UP = 1+10⁻¹² (`cells/leaf_setup.py:21`). Then d₁, d₂, d₃ are added and the result is multiplied by UP.

**Why.** All terms are ≥ 0. Each term has at most 12 roundings (a square counted as 8, as on the page of `cells/charges.py`), and at most 32 terms are not 0 (adding 0 is exact). Python's `sum` of n ≤ 32 such numbers has a relative error of at most (n+10)u (*specification: `Audit/Common/Assumptions.md`, section 8, L10; documents and source of Python 3.13; an error of 8000u would still be covered*). So a computed sum is ≥ (1−55u) times the exact one, and RN(UP²) ≥ 1+18000u covers this. The last addition and the last product lose at most 3u, against UP ≥ 1+9000u. ∎

**In Lean.** `charges_table.contract` (`cells/suprema_stage.lean`). It proves conclusion 3 for one cell, lines 74-90. Conclusion 2 stands there as a definition (`free_length`) without a theorem. Not in Lean: conclusions 1 and 4. Assumptions:
- S_d, G_d, W_d, O_d, κ_d are finite and ≥ 0; β, Υ, ℓ are finite and > 0.
- The list of shifts has at most 2000 entries. *At most 100, by the data checks above, by reading.*
- d₁, d₂, d₃ are finite, ≥ 0, large enough and at most 10³⁰⁵. *Contract of `deactivated_charges`; the size is `RemainderCharges.deactivated_charges.le_1e305` (`cells/ChargeSizes.lean`), from the assumptions of that contract. The two theorems are not joined in Lean.*
- No product or quotient of lines 76-79 underflows or overflows. *The rerun.* The statement also asks that the additions of the three sums stay finite; no line tests this, it follows by hand from the number of terms.
- The squares W_d², O_d² lie in the range for which the library's power is assumed accurate (`SqInDomain`). *The rerun.*
- The facts about the library called `OutsideFactsV5`. Used here: the error of the library's power for a square.

That the three sums stay far below overflow is proved in `cells/SumUpper.lean` from the rerun and the length. No example with all assumptions is written.

**Used by.** `run` (line 113). The stored numbers are read at `weights/tail.py:265-328` and `exterior/labels.py:85-88`; `count/count.py:340` stores a check sum of them.

**Open.** Nothing.

## `run` (lines 97-137)

It computes the bounds for all cells and stores two results. There is no rounding in its own lines.
*Assumptions.* The options of block 1 (line 32) stand for all blocks. Used are the oversampling, Q, and what `remainder_charges_of` takes from the options. All of these are the same in all runs (*test* `count/count.py:98-109`; for the oversampling also `cells/leaf_setup.py:385`; for the object of the charges see the page of `cells/leaf_setup.py`). The weight table gives β and Υ (*test* line 101). If one process on a card fails, the stage ends without a result (`driver/ranks.py:87-101`). Each card has one process and one stream, and the fault word is read after each bound (`cells/suprema.py:249, 268`).
*What the readers use.*
1. `cell_constants` holds for every cell of the mesh the three outputs of `cell_suprema`, unchanged, and the oversampling. Every cell occurs once: the process number k takes the cells k, k+world, … of one list (line 50), and line 111 tests that the set is complete.
2. `deactivated_charges` holds in one common order the cells, their boxes, ℓ, the charges, and λ, g₀, g₁.

*A remark on three stored flags.* Lines 125-127 store the constants 1, 0, 0. The readers test them (`cells/leaf_setup.py:385-389`). Such a test can only notice results of another version of the program. It says nothing about the computation.

## Other functions

| function | lines | class | remark |
|---|---|---|---|
| `_cost_order` | 35-41 | glue | a permutation of the cells, the expensive ones first |
| `_on_card` | 44-56 | glue | calls `cell_suprema` for the cells of one card; the option "parts by shift" is on; in `run` |
| `units` | 93-94 | glue | the stage has one unit |
| `merge` | 140-150 | glue | copies the flags into the summary; `passed` is always true, so it is no test |
