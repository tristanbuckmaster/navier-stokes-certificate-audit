# cells/closing.py

This file holds small tables of constants and one rule of thumb. A leaf of block l is coupled to blocks l+d. A row u of one block and a vector z of the other are coupled by 2 Re u\*z. This is ≥ −u\*Mu − z\*M⁻¹z for every positive definite matrix M, the *closing matrix*. `closing_coefficients` proposes the numbers from which `cells/band_closing.py` makes M.
`row_weight` gives the weight τ of the equations of block l, again a free positive number. The results go to `cells/leaf_data.py` and `cells/leaf_setup.py`.

## `row_weight` (lines 27-28)

It returns, for an integer l, the nominal weight of the rows of block l: 200, 100, 60, 40 for |l| from 0, 5, 7, 10 on. The value is a double that is exactly this integer. It is > 0, finite, and depends on |l| only. Since the last threshold is 0, there is always a value. *Assumption:* l is a number. *Caller: all three calls pass a block number, an integer: `cells/leaf_setup.py:158` (all l from 0 to l\*, for the largest weight), `cells/leaf_setup.py:239` (the nominal weight), `cells/leaf_setup.py:245` (no table in the options).* The callers use that the value is positive, that it is the same for l and −l, and that the largest value over the blocks bounds each of them. How large it is does not matter for correctness: each τ > 0 is allowed. The envelope of the weights that the end of the proof uses is tested by itself (`count/count.py:140-143`, called at `count/count.py:234`). Open: nothing.

## `closing_coefficients` (lines 35-51)

The six numbers are a proposal. The matrix made from them is tested at `cells/band_closing.py:51` and `cells/band_closing.py:493-496`. If the numbers are bad, a test fails and there is no result. This section is here because `cells/block_leaves.py` relies on one property of the last three numbers.

**Assumes.**
- The factor f of the cell is > 0 and finite. *Later test, on the same list of cells: `count/count.py:143`, called at `count/count.py:234` and demanded at `:235` (0 < `taufac` ≤ 1; "not a number" fails). It runs after the leaves, and a run that ends with PASS has passed it (`Audit/Common/Words.md`, section 4).*
- N ≥ 1, the number of shifts. *Caller: `cells/leaf_data.py:223-224`, the only call. It passes the length of the list of shifts, and a pair (a, b) with b = a + d exists only if there is a shift d.*
- w, the bound of the velocity for the shift d, is a finite number > 0, and w² is not 0. *If w² = 0, the division at lines 46 and 49 stops the program. Finite, and 0 or at least about 10⁻⁹⁰: contract of `cell_suprema` (`cells/leaf_data.py:52-67`).*
- The number `yg` is ≥ 0. *Caller: it is the first number y₀ of `CellBlock.yg` (`cells/leaf_data.py:137-145`). That section concludes y₀ ≥ Σσ_|d|, and all σ are ≥ 0.* It is needed for b ≥ 0 only. With a negative number σ could be negative, b too, and the root would be complex. Nothing is assumed of the bound of the strain.

**Concludes.** One output, a tuple (a, b, k₀, c₁, c₂, c₃) of doubles. a > 0 and b ≥ 0. c₁ = c₂ ≥ 0.002/N and c₃ ≥ 25·c₁, both up to rounding. So c₁, c₂, c₃ are > 0.

*What the callers need.* `closing_key` (`cells/band_closing.py:19-28`) puts the reference frequency of the row into the key of the closing matrix exactly if one of the numbers 5, 6, 7 of the list is not 0, that is c₂, c₃ or a seventh one, which is always 0. As c₂ > 0, the frequency is always in the key. `cells/block_leaves.py:345-355` relies on this when several blocks share one form. `_closing_capped` (`cells/leaf_data.py:226-240`) changes a and b only.

**Computes.** Let d be the distance of the two blocks. W(l) falls from 200 to 10 with |l| (lines 13-14). D(d) = 1, 6, 30, 300 and C(d) = 1, 0.25, 0.01, 0.001 for d = 1, 2, 3 and all others.
- σ = max(strain bound, 0.25) + the number `yg`;
- P = W(l)·D(d)·f, P' = min(1000·f·N, 0.03·max(1, σ)/w²), C' = C(d)·min(1, P/P'), P″ = max(P, P');
- P_h = min(P″, 1.2σ/w²), with 0.15σ in place of σ if d ≠ 1;
- the output is 1/P″, 1/P_h − 1/P″, 0.45·√σ, 2C', 2C', 2C'/q, where q lies between 0.002 and 0.04.

**Why.** P ≥ 10·D(d)·f and P' ≤ 1000·f·N, so P/P' ≥ D(d)/(100·N). In the four cases C(d)·min(1, D(d)/(100N)) is at least 0.01/N, 0.015/N, 0.003/N and 0.001/N, and c₁ is twice C'. Since q ≤ 0.04, c₃ = c₁/q ≥ 25·c₁. And P_h ≤ P″ gives b ≥ 0, since rounding keeps the order.

**Used by.** `cells/leaf_data.py:223` (`_closing_base`), from there `cells/leaf_data.py:226-240`, `cells/leaf_data.py:242-244`, `cells/band_closing.py:320`, and the keys at `cells/band_closing.py:19-28`. The books of two leaves that share a matrix must show the same numbers (`assembly/index_checks.py:1050-1053`).

**Open.** Nothing.

## Other functions

| function | lines | class | remark |
|---|---|---|---|
| `_step` | 23-24 | glue | the value that belongs to the first threshold ≤ \|l\|; both tables end with the threshold 0, so there always is one |
| `low_test_weight` | 31-32 | part of `closing_coefficients` | W(l): 10, 12, 14, 17, 22, 28, 36, 50, 90, 150, 200 for \|l\| from 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 0 on |
