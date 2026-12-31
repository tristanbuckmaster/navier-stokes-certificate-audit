# cells/budgets.py

A *mode* (n, l) of a cell [r₁,r₂]×[z₁,z₂] is one Fourier coefficient of the unknown field; k = n·m. In the matrix of a cell its strain s and vorticity ω are polynomials of degree ≤ Q in r and z, its velocity v one of degree < Q. The rest of higher degree does not stand in the matrix. This file computes, with ordinary doubles on the host, the numbers that pay for this rest.
`tail_budgets` does it for the modes in the matrix, `band_weights` for the modes that couple to them and are not in it. The results go to `cells/leaf_data.py`, `cells/charges.py` and from there into the matrix.
*Notation.* u = 2⁻⁵³, RN is rounding to nearest. UP = RN(1+10⁻¹²) = 1+9008u. DOWN = RN(1/UP) = 1−9008u. RN(10⁻¹²) ≥ 9007u, RN(10⁻¹¹) ≥ 90071u, RN(10⁻¹³) ≥ 900u. *Held* means: the double that the function has, read as an exact number.
*The rerun* is `checks/underflow.py:104-171`. It makes the same scalars again and records the smallest and largest product, quotient and square. The record is tested at `checks/underflow.py:206` and demanded at `checks/underflow_stage.py:42`; sharper limits, 10⁻¹⁰⁰ to 10¹⁰⁰, stand at `checks/side_conditions.py:616-622` and are demanded at `checks/side_conditions.py:736-738`.

## `raise_` (lines 18-20)

**Assumes.** v is a double. Nothing else: no bound on its size, and underflow is allowed.

**Concludes.** One output, a double r. If v is finite, then r = +∞ or r ≥ v + 8990u·|v| + 10⁻³⁰¹. If v = +∞, then r = +∞. If v = −∞ or v is not a number, then r is not a number.

**Computes.** r = RN(RN(v + RN(c·|v|)) + d) with c = RN(10⁻¹²) and d = RN(10⁻³⁰⁰).

**Why.** c·|v| is rounded with an error of at most u·c·|v| + 2⁻¹⁰⁷⁵. The two sums lose together at most about 2u·|v| + 2u·d. As c ≥ 9007u, more than 8990u·|v| and more than 10⁻³⁰¹ are left.

**Used by.** Lines 83-87, 100, 101, 113 of this file.

**Open.** Nothing.

## `top` (lines 23-26)

The larger of two doubles a, b, exactly. If one of them is not a number, the *test* at line 25 fails and there is no result; Python's own maximum would depend on the order. Infinite values are allowed. Used at lines 86, 142, 144 and 149, always with 0 as the first number. The callers use: the result is ≥ 0, ≥ the second number, equal to one of the two, and never "not a number". Open: nothing.

## `low` (lines 29-32)

The smaller of two doubles a, b, exactly. If one of them is not a number, the *test* at line 31 fails and there is no result. Used at lines 74 and 77 for the eigenvalues of the two directions, and at line 151 in a branch that no certified call takes. The callers use: the result is ≤ both numbers and equal to one of them. Open: nothing.

## `lower_difference` (lines 35-37)

**Assumes.** a and b are doubles. Nothing else.

**Concludes.** One output, a double r. It is never +∞. If r is a number, then r ≤ a − b as exact numbers (r = −∞ is possible). If a, b, r are finite and |a|+|b| ≥ 2⁻¹⁰²², then even r ≤ a − b − 90000u·(|a|+|b|). If a or b is not a number, r is not a number.

**Computes.** r = RN(RN(a−b) − RN(c·RN(|a|+|b|))) with c = RN(10⁻¹¹).

**Why.** RN(a−b) is wrong by at most u(|a|+|b|), and not at all if the result is below 2⁻¹⁰²². The product loses at most 2u·c·(|a|+|b|) and 2⁻¹⁰⁷⁵. The last rounding costs at most 2u(|a|+|b|). For |a|+|b| < 2⁻¹⁰²² both sums are exact, the product is ≥ 0, and the last difference is exact. If a−b overflows to +∞, then |a|+|b| overflows too, and ∞−∞ is not a number.

**Used by.** Lines 134-136, 140, 141, 145 of this file; lines 148-150 in the branch that is not taken.

**Open.** Nothing.

## `tail_budgets` (lines 59-118)

*Exact objects.* Put s = 1 if r₁ = 0, else 0. Put r̲ = r₁ and r̄ = r₂, or r̲ = r̄ = 1 if r₁ = 0. For a double x, "x as an exact number" is meant in all formulas.
- λ_r(j) = 4j(j+1+s)/(r₂−r₁)², λ_z(j) = 4j(j+1)/(z₂−z₁)².
- Λ = r̲·min(λ_r(Q+1), λ_z(Q+1)) + max(|k|−2, 0)²/r₂; Λ_ω is the same with |k|−1 in place of |k|−2; Λ_v = min(λ_r(Q), λ_z(Q)).
- c_ω = λ − a_ω, c_s = ½κ(g₀+g₁)ell − a_s, c_v = ½κ(g₀+g₁)/ell − a_v.
- M(c) = max(r̲c, r̄c). This is the maximum of ρc over all ρ between r̲ and r̄.

**Assumes.**
- The box holds four finite doubles with 0 ≤ r₁ < r₂ and z₁ < z₂. *Data check: each box is that of a cell of the quadtree (`cells/skeleton.py:29-30`, `cells/mesh.py:73-77`), whose root has the size 40960 (`checks/side_conditions.py:672-674`); doubles by `data/read.py:841-844`.*
- k = 0 if r₁ = 0. Otherwise the terms with 1/r₂ in Λ and Λ_ω would be wrong. The fractions in `checks/side_conditions.py:349-375` use the same formula and would not notice it. *Data check: `cells/skeleton.py:31`; test: `cells/cell_geometry.py:299`.*
- Q is an integer ≥ 2, so Λ_v > 0. *Test: `cells/cell_geometry.py:299` (Q ≥ q+2 and q ≥ 2).*
- e > 0, e_ω ≥ 0, and the five weights are finite. *Data check: `checks/mode_rule.py:50-52` for the weights of the table; `checks/mode_rule.py:58` for the default weights (c < θ < 1). The callers hand on x − 10⁻¹⁵|x|, which keeps the sign (`cells/leaf_setup.py:29-31`). `mode_charges` lowers a_ω, a_s, a_v further by the charges (`cells/charges.py:327-339`). That they stay finite: the rerun, which notes the product δ below; it contains the moduli of all three.*
- C holds finite numbers λ, g₀, g₁ ≥ 0 and κ. That they bound the field is not needed for the conclusions below, only for their use. *Caller: contract of `field_constants` (`cells/charges.py:240-258`).*
- ell > 0 and finite. *Caller: `cells/charges.py:315` demands equality with a number that is > 0 by the test `cells/charges.py:224`; `cells/leaf_data.py:332` gives the same kind of number for a proposal; `checks/underflow.py:152`. Finite: the box is finite and r₂−r₁ > 0.* The branch for a missing length (line 78) is never taken, because all calls give one.
- Six shares ≥ 0. *Data check: `checks/mode_rule.py:22-24, 60`.* The numbers 2 and 3 are > 0: *`checks/clauses.py:835-838`.* The number 4 is > 0 where hold columns are: *`checks/clauses.py:841-844`.* All runs of blocks have the same shares: *`count/count.py:108-109`.* That the sum is at most 1+10⁻¹⁵ is a *test* at line 89.
- Both extras are 0. *Caller: `cells/charges.py:341`, see that page; all other calls leave them out. Tested again: `checks/side_conditions.py:365`.* For positive extras the function adds them on the safe side; this is not worked out here.
- No underflow and no overflow in the products, quotients and squares. *Data check: the rerun; the certified call is repeated at `checks/underflow.py:166`, the one with the default weights at `checks/underflow.py:152`.*
- The square x² of the C function `pow`, which Python uses for the squares of the sides and of r₂, is wrong by at most 1000u·x². *Checked for the certified run: the widths, heights and outer radii of all 2,548 cells were squared again on the same model of processor and with the same C library, and compared in fractions; all these squares are exact (recorded in `Audit/Common/Sources.md`). For other data only the manual of the library remains (`Audit/Common/Assumptions.md`, section 5: 1 unit in the last place, measured).*

**Concludes.** Outputs: "None", or a new table of 18 numbers. No argument is changed. "None" claims nothing. If a table comes back, then:
1. A_ω ≥ M(c_ω), A_s ≥ M(c_s), A_v ≥ M(c_v). More exactly, each is larger by at least 8990u times the modulus of the right side.
2. a_vK ≥ max(0, A_v + β_v + λ_v + γ_v).
3. β_s, λ_s, β_v, λ_v, γ_s, γ_v are ≥ 0 and finite, and each is > 0 if its share is > 0.
4. **The budget inequality:** e·Λ ≥ A_s + 2·max(0, M(c_ω) − e_ω·Λ_ω) + β_s + λ_s + γ_s + a_vK/Λ_v.

All four are statements about held numbers, without rounding. 1 and 4 stay true if the weights are replaced by larger ones and λ, g₀, g₁, κ by smaller ones, with the same table.

*What the leaves need* is (H7) of `Audit/Common/CellForm.md`, and conclusions 1, 2 and 4 give that hypothesis. The proof that they pay for the part of higher degree is step 5 there. What is left over is used later: β_s, β_v in step 6, λ_s, λ_v in step 8, γ_s in step 12; γ_v is not used. For the part of higher degree only M(c_ω) is needed, not A_ω. So 4 is enough in the form given.

*With A_ω in place of M(c_ω)* the inequality is stronger. This is what `checks/side_conditions.py:349-375` tests in fractions. It does **not** follow from the test at lines 115-117: T̂ is rounded, and its error u·T̂ can be as large as u·|A_s|/2, while the margins are only some 7900u·e·Λ. So it can fail only if |A_s| is above some thousand times e·Λ. In artificial examples with |A_s| above about 10⁶·e·Λ it is false by a few last digits although this function returns a table. The leaves do not need it.

*Other entries of the table.* α_s, α_v, the two numbers "own", Λ, Λ_v, ell and the room are read by nobody (`cells/leaf_data.py:23-24` is the list of what is read). γ_v is 0 in a passing run (`checks/side_conditions.py:365`).

*Not a number.* It never gives a table: λ_r, λ_z and A_ω − e_ω·Λ_ω are refused by `low` and `top`. If A_s or A_v is not a number, neither is the room, and line 90 gives "None". A value −∞ turns into "not a number" in `raise_`, so it ends in the same way.

*Failure.* If a test fails, there is no table. In a leaf of a block l ≥ 1 this is caught at `cells/block_leaves.py:249`, in block 0 at `cells/block_leaves.py:304`. No number of the failed call is kept: the block is recorded as failed (`cells/block_leaves.py:267-268, 305`), and `count/leaf_stage.py:87` stops the stage. This file starts no work on the card. The same holds for "None", which `cells/leaf_data.py:352` refuses for a mode of the leaf.

**Computes.** A hat means "computed".
- Λ̂, Λ̂_ω, Λ̂_v: the formulas above, then times DOWN.
- δ = r̄·(|a_s|+|a_v|+|a_ω|+|λ|)·10⁻¹³. A_ω, A_s, A_v = `raise_`(M(c)) + δ, where M(c) is computed from the two ends.
- α_s = `raise_`(A_s + 2T̂) with T̂ = max(0, A_ω − e_ω·Λ̂_ω); α_v = `raise_`(A_v).
- room R = (e·Λ̂ − α_s − max(α_v, 0)/Λ̂_v)·(1−10⁻⁹). *Test* at line 90: R > 0, else "None".
- β_s, λ_s, γ_s = share·R. β_v, λ_v = share·R·Λ̂_v + p with p = ½·max(−α_v, 0)·DOWN; γ_v = share·R·Λ̂_v.
- a_vK = `raise_`(max(α_v+β_v+λ_v+γ_v, 0)).
- *Test* at lines 115-117: e·Λ̂ ≥ (α_s+β_s+λ_s+γ_s+a_vK/Λ̂_v) + 10⁻¹¹·R.

**Why.**
- *1.* The errors in c and in the product with ρ are below 8u·|M(c)| + 5u·r̄|a|, with a the weight in c. `raise_` adds about 9007u·|M(c)|, and δ ≥ 890u·r̄|a|.
- *2.* α_v exceeds A_v by 8990u|A_v|, and `raise_` adds more; the sum loses at most 4u(|α_v|+β_v+λ_v+γ_v), and this is small against both, also when α_v and 2p cancel.
- *4, left part.* α_s ≥ A_s + 2T̂, since `raise_` pays for the one rounding. T̂ ≥ T = max(0, M(c_ω) − e_ω·Λ_ω): if T > 0, then A_ω ≥ (1+8990u)·M(c_ω), Λ̂_ω ≤ Λ_ω, and the difference loses only the factor 1−u.
- *4, the sum.* Λ̂ ≤ (1−7900u)Λ, and the same for Λ_v: DOWN takes off 9008u, the square and the other roundings add at most 1010u. (One of these roundings occurs only for |k| above about 9.4·10⁷: then the whole number (|k|−2)² or (|k|−1)² can be above 2⁵³, and it is rounded when it becomes a double.) By the definition of R, |α_s| ≤ 1.01·R + a_vK/Λ̂_v if α_s < 0, and α_s ≤ e·Λ̂ else. So the right side of the test loses at most 8u·(3R + 2a_vK/Λ̂_v + e·Λ̂). The margins 90071u·R, 7900u·a_vK/Λ̂_v and 7900u·e·Λ pay.

*Reach of the conclusions.* They hold for the doubles of each call, on any machine; only the range assumption is tested in another process, with limits (10⁻¹⁰⁰ and 10¹⁰⁰, `checks/side_conditions.py:616-622`) that are far from the ends of the range of doubles. That two machines give the same doubles is not claimed (`Audit/Common/Assumptions.md`, section 8, L10).

**Used by.** `cells/charges.py:336` (`mode_charges`, the only certified use; from there `cells/leaf_data.py:321`, the matrix at `cells/cell_form.py:428-433, 488-490, 550, 587, 777-778`, and the test in fractions `checks/side_conditions.py:429`); `cells/leaf_data.py:332` (default weights, a proposal for K₀ and a closing matrix); `checks/underflow.py:152` (rerun); `checks/selftest_stage.py:737` (self-test).

**Open.** Nothing.

## `band_weights` (lines 121-151)

A *band mode* couples to the modes of the matrix but has no unknowns there. It is removed by completing a square, and Λ_s > 0 is the weight of its strain that may be used for this. In this section k means |k|.

**Assumes.**
- 0 < r₂ < ∞. *Data check as in `tail_budgets`.*
- k ≥ 2 for the certified calls. *Caller: `cells/leaf_data.py:271`: a band mode has |n| > J ≥ 0, and m = 19 by `checks/clauses.py:345-349`; also m ≥ 3 by `data/read.py:183`. `checks/underflow.py:170`: the same modes.*
- e, e_ω ≥ 0; the weights are finite. *Data check: `checks/mode_rule.py:50-52`, and `checks/mode_rule.py:58` for the default weights; lowered as above.*
- λ, g₀, g₁ ≥ 0, κ > 0, finite. *Caller: `field_constants`, as above.*
- ell > 0. *Caller: the ell of the cell; tested equal at `cells/charges.py:369` in the call that makes the last argument.*
- The three added charges d_ω, d_s, d_v are finite. *Caller: contract of `band_charges` (`cells/charges.py:365-376`).* They are left out only at `cells/leaf_data.py:294`, a proposal.
- No underflow, no overflow. *Data check: the rerun, `checks/underflow.py:170`, with the same arguments.*
- x² as in `tail_budgets`. *Checked for the certified run, as there.* This is r₂² at 139, 140 and 144. The squares of the whole numbers made from k (75, 76, 139, 140, 144) are exact. All these are powers of Python numbers, none of an array.

**Concludes.** One output: "None", which claims nothing, or a pair. For k ≥ 2 the pair is (Λ_s, None) with 0 < Λ_s ≤ W, where, without rounding,

W = e(k−2)²/r₂² + a'_s − ½κg₁·ell − 2·max(0, λ − a'_ω − e_ω(k−1)²/r₂²) − κg₀r₂/(k−1) − max(0, ½κg₁/ell − a'_v)·r₂²/(k−1)²,

and a'_ω = a_ω − d_ω, a'_s = a_s − d_s, a'_v = a_v − d_v.
- W grows with the five weights and falls when a constant or a charge grows. So the bound also holds for larger weights, smaller constants and smaller charges.
- *What the leaves need* is (H10) of `Audit/Common/CellForm.md`; W is the same formula. That Λ_s ≤ W pays for a band mode is step 9 there.
- "None" as second entry says: the velocity is already paid for in W. That is right because k ≥ 2 gives |v| ≤ r₂|s|/(k−1).
- *Size.* With p = RN(10⁻¹¹·(|gain|+cost)), a product that the rerun notes, u·p < Λ_s ≤ 1.01·10¹¹·p. With the sharper limits of the rerun, 10⁻¹¹⁶ < Λ_s < 10¹¹². The quotients 1/Λ_s at `cells/cell_form.py:783-787` need this.
- "Not a number" gives no pair: `top` refuses it, or line 146 finds that it is not > 0.
- *Not covered:* k < 2, lines 147-151, with two weights. No certified call takes it, by the second assumption.

"None" for a band mode of a leaf stops the block at `cells/leaf_data.py:276`; it is allowed at `cells/leaf_data.py:279-281`, where other blocks are only looked at.

**Computes.** κ⁺ = κ·UP. The three a' with `lower_difference`. Then
- gain = e(k−2)²/r₂²/UP + a'_s;
- x_ω = −`lower_difference`(a'_ω + e_ω(k−1)²/r₂²/UP, λ), x_v = −`lower_difference`(a'_v, ½κ⁺g₁/ell);
- cost = ½κ⁺g₁·ell + 2·max(0, x_ω) + κ⁺g₀r₂/(k−1) + max(0, x_v)·r₂²/(k−1)²·UP;
- Λ_s = `lower_difference`(gain, cost). *Test* at line 146: Λ_s > 0.

**Why.** Each a' is at most the exact one. Each product in `gain` is divided by UP. It has at most five roundings and the error of the square r₂², at most 1000u; the 9008u in UP pay for both. (The fifth rounding occurs only for k above about 9.4·10⁷, where the whole number (k−2)² or (k−1)² need not be a double.) So only the last sum can be too large, by u·|gain|. x_ω and x_v are at least the exact differences, since `lower_difference` takes off 90000u of both sizes and the inner sum loses u. Each of the four terms of the cost is at least the exact one: 9008u against at most eight roundings and the error 1000u of the square; the three sums lose at most 3u·cost. The last `lower_difference` takes off 90000u·(|gain|+cost).
*Size.* Let D = RN(gain−cost). Λ_s > 0 gives D > p, both are multiples of the last digit of p, and this digit is larger than u·p. And D ≤ RN(|gain|+cost).

**Used by.** `cells/leaf_data.py:271` (`weights_of_band`, certified), `cells/leaf_data.py:294` (`band_weight`, a proposal for a closing matrix), `checks/underflow.py:170` (rerun).

**Open.** Nothing.

## Other functions

| function | lines | class | remark |
|---|---|---|---|
| `_radial_factors` | 40-43 | part of `tail_budgets` | the pair (r̲, r̄): (r₁, r₂), or (1, 1) if r₁ = 0; exact |
| `_radial_eigenvalue` | 46-50 | part of `tail_budgets` | λ_r(j); the numerator is an exact integer, then a difference, a square, a quotient |
| `_vertical_eigenvalue` | 53-56 | part of `tail_budgets` | λ_z(j), in the same way |
| UP, DOWN | 14, 15 | constants | 1+9008u and 1−9008u; UP is also used at `cells/suprema.py:27` |

*Random tests.* The formulas were written again and compared with exact fractions; the program was not run. No violation: `raise_` on 200,000 numbers and `lower_difference` on 300,000 pairs, special values included; conclusions 1, 2 and 4 of `tail_budgets` on 180,000 tables and conclusion 4 on 540,000 more near the corner with large |A_s|, where the relative margin was always above 18000u; `band_weights` on 460,000 pairs. The second reader did the same with a program of their own: 200,000 numbers and pairs, 46,000 tables, 206,000 more with |A_s| from 10² to 10⁸ times e·Λ, and 72,000 band pairs with the size bound. No violation.
