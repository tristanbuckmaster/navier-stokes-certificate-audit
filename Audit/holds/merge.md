# holds/merge.py

The orbit data contain k forces b_h and k generators g_h. The count uses fields in their place: for the forces the fields with the stored columns (values B_h, gradients B′_h), for the generators a spline field X_h. `holds/enclosures.py` bounds the errors in six parts (three for each family).
This file checks that the six parts fit together and adds them. It forms
- for each cell three error numbers eb, eX, xD, and compares them with the numbers in the data that the leaves use;
- for the generators a bound of Σ c_h(g_h − X_h) in the L² norm, for all real vectors c, in two forms: one number (`eps_Xi`, and with the weight `eps_chi`), and a matrix with remainders (`pin_gram`).

**State.** Every contract has its proof, for data without a cell corner on the rounded radius of the support (`_stack`, Open) and with a limit for the spline table (both are so for the data of the run, by reading).

The results go through `holds/stage.py:66-75` to `models/stage.py:152-178` and to `final.py:475-493`.

**Notation.** u = 2⁻⁵³; `:25` is a line of the file named last before it, or of this file. "Stops" means: an error ends the merge, the stage has no result, and nobody catches it.
- N is the L² norm over the whole space, |c| the length of c. K = [r₁,r₂]×[z₁,z₂] is a cell. UP is the double nearest to 1+10⁻¹²; it is ≥ 1+10⁻¹², that is 1+9007u.
- A *mode* is a pair a = (n,l) of the list of the splines; mult(a) = 1 for (0,0), else 2, because the opposite mode is not in the list. N(F)² = 4π Σ_K Σ_a mult(a) ∫_K r|F_a|² dr dz.
- e2(K, a, kind) is the bound of the parts for ∫_K r Σ_h|D_h,a|² dr dz. For family b, D_h = b_h − B_h in kind 0 and D_h = ∇b_h − B′_h in kind 1. B_h has the stored coefficients b, B′_h the stored coefficients Xb (`holds/enclosures.py:584-585`). They were rounded separately, so B′_h is not exactly ∇B_h. The leaves use the same two. For family X there is only kind 0, with D_h = g_h − S_h, and S_h is the spline field with the coefficients that the program holds. S_h − X_h is bounded by `rounding2`.
- `final.md` writes X_l for the generator and Φ_l for the spline. Here these are g_l and X_l.

## `_exact` (lines 37-39)

**Assumes.** x is a number that Python can turn into a double. *Caller: :136-146, eleven doubles.*

**Concludes.** One output, a fraction q; nothing is changed.
- If x is finite: q is the shortest decimal text that is read back as x. So |q−x| ≤ u|x|, or ≤ 2⁻¹⁰⁷⁵ if |x| < 2⁻¹⁰²². **q can be smaller than x.** Example: for the double nearest to 0.1, q = 1/10 < x. For x = 0, q = 0.
- If x is infinite or NaN, Python raises an error and the merge stops.

So the results are not upper bounds by themselves. Who pays the loss u for each call:

| value | who pays |
|---|---|
| `eps_b`, `eps_l`, `eps_Xi`, `eps_chi` (:136, 137, 139, 141) | the last factor UP in :122, 124, 136, 137 |
| `round_Xh` (:140) | the factor 1+10⁻⁹ at `holds/columns.py:79` |
| `ET` (:143) | the factor 1.001 in `final.py:492` |
| `round_Xi2` (:144) | the factor 0.97 in the contract of `HoldSplines.columns` |
| `eps_Xi_frobenius`, `ET_root`, `round_b`, `round_Xb` (:138, 142, 145, 146) | nobody; no later stage reads them |

**Computes.** The text of the double and its value as a fraction.

**Why.** The shortest text lies in the interval of the numbers that are rounded to x. Its half length is at most u|x|.

**Used by.** `merge_parts` :136-146.

**Open.** Nothing.

- **[Lean]** `_exact.contract` and `_exact.exists_result` (`Audit/holds/merge.lean`) are the conclusions for a finite x: the two error bounds and q = 0 for x = 0. The Lean model asks only that q is read back as x, not that it is the shortest such text.

## `_stack` (lines 42-65)

**Assumes.**
- `parts` are three tables of `family_part` for one family, from one run. *Caller: :82, 83, with the lists of `holds/stage.py:59`.*
- `cells` gives each cell of the count and its box in doubles. *Caller: `holds/stage.py:65` with :29.*
- In each part `e2` has one row for each key, in the same order. *Contract of `family_part`. Test: clause `holdParts`, `checks/side_conditions.py:202-211, 602-604`. It is not tested here.*
- A cell with hypot(r₁,z₁) ≥ ϱ, both sides as held, has D_h = 0 for all h. Here ϱ is the entry `radius` of the first part. *Contract of `family_part`, third case:* it holds if the exact radius of the last knot is R_last ≤ ϱ(1−2u). **[warning]**: no line tests it, but this data keeps it (settled by reading, see Open).

**Concludes.** Two outputs: the list of the keys and the joined array e2; row number i of the array belongs to key number i. Nothing is changed. If it returns:
1. Each cell with held hypot(r₁,z₁) < ϱ is in the list exactly once, and no other cell. If ϱ is NaN, no comparison is true; then no cell is allowed, and the merge stops because the parts are not empty.
2. Each part has computed with the same boxes as `cells`, compared as doubles.
3. All parts have the same list of modes, in the same order.
4. Each part has watched at least one operation of the range monitor.
5. All entries of e2 are finite and ≥ 0.

The radii of the second and third part are not compared. This is harmless: with another radius they would have other cells, and the test :48 would fail, or the cells are the same and the radius does not matter.

**Computes.** Comparisons and copies; the only rounded number is hypot(r₁,z₁). It is formed in the same way as in `holds/enclosures.py:761`, so equal boxes give equal decisions.

**Why.** The tests :48, 54, 60-62 say this directly. A comparison with NaN is false, so NaN in e2 fails.

**Used by.** `merge_parts` :82 (family b), :83 (family X).

**Open.**
- **[warning]** *A cell at the edge of the support can be missing without a message* (:45-47; the choice is made at `holds/enclosures.py:760-761`, and here the same comparison is repeated, so the test :48 cannot notice it). The radius ϱ is the larger one of two numbers: the held radius of the last knot, and the radius of the splines. The first can be smaller than the exact radius R_last.
  *Example:* L₀ = 20, last knot t = (27·2⁵³+1)/(31·2⁵³), a double. The exact radius L₀t/(1−t) is 135+4.3·10⁻¹⁵, the held one is exactly 135. The cell with near corner (135,0) has distance 135, and 135 < 135 is false. So it is not in the list, although the field of the data may be ≠ 0 on a tiny part of it (spline radius ≤ 135 assumed). The numbers were checked in fractions.
  *Who relies on it:* `merge_parts`, for its conclusion 3; through it the leaves (error 0 is assumed for this cell; `models/stage.py:164-177` looks only at the cells in the list) and `pin_charge` in `final.py`.
  *Can the certified run reach it?* No, on this data, by reading (`LIMITS.md`, section 0 and row 3). ϱ is held as 165 exactly in all six parts, and no corner of a cell is nearer to 165 than 0.0758. So a cell that is not in the list has a distance of at least 165.07 from the origin. The field of the data ends at R_last, and R_last ≤ 165(1+10⁻¹⁵), because the held radius of the last knot is ≤ 165 and errs by a few u. The splines end before 165.04, also if `hypot` of NumPy errs by 10⁻⁴ (`SplineTree.__init__`, conclusion 3). So D_h = 0 on this cell. The nearest knot below 165 has the radius 163. If it is a knot of the forces and generators, then even R_last ≤ 163, because the last knot is the first one from 135−10⁻⁶ on (`holds/enclosures.py:159`); then the third case of `family_part` holds. `LIMITS.md` does not say of which mesh this knot is, and the result does not need it. No line of the program tests any of this.
  *Repair for other data:* a factor 1+10⁻¹³ on ϱ at `holds/enclosures.py:760`, and the same factor at `checks/data_conditions.py:413`. The first arrives here through the entry `radius`. Without the second the pieces of an added cell would not be tested.

## `positive_definite` (lines 68-77)

**Assumes.** M is a square matrix of balls that contain the entries of a real **symmetric** matrix A. *Caller: :116, only. There A = λ·I − GH with doubles λ and GH. GH is symmetric as doubles, because :108 forms the same sum for (i,j) and (j,i). Off the diagonal the entry is 0·λ − GH_ij, exact if λ is finite; otherwise it is NaN and the test below fails. On the diagonal the difference of two exact balls is formed with 100 bits (:113-115), so the ball contains it.*

**Concludes.** Outputs: true, or the merge stops; M is overwritten with intermediate values, and the caller does not read it again. If it returns, A is positive definite: cᵀAc > 0 for all c ≠ 0. For k = 0 it returns true.

This function has the same name as one in `plane/check_dual.py:60`, which is another function.

**Computes.** Elimination without exchange of rows, in ball arithmetic: for p = 0, 1, … the pivot M_pp must be > 0; then M_rc is replaced by M_rc − (M_rp/M_pp)·M_pc for r, c > p.

**Why.** The balls contain the numbers of the exact elimination. The test :72 is true only if the whole ball is > 0; it is false for NaN. So all exact pivots d_p exist and are > 0, and A = L·diag(d)·Lᵀ because A is symmetric. The precision has no influence on the truth of this, only on success.

**Used by.** `merge_parts` :116.

**Open.** Nothing.

- **[Lean]** `positive_definite.contract` (`Audit/holds/merge.lean`) is the step on the exact numbers: a symmetric matrix whose pivots are all positive has a positive quadratic form. That the Arb balls contain the exact pivots is not in Lean.

## `merge_parts` (lines 80-157)

**Assumes.**
- `b_parts`, `X_parts` are the three tables of each family from one run, with the same list of modes in both families. *Caller: `holds/stage.py:59, 65`. Both families take the list of the same spline file (`holds/enclosures.py:246`). The tests in `_stack` compare only within a family.*
- `e2` ≥ the integral named above; for X also the entries `gram`, `gram_length`, `gram_additions`, `tail`, `rounding2` as concluded for one part. *Contract of `family_part`, `cell_errors` and `_quadrature` in `holds/enclosures.py`. They hold only if all six parts have 0 range events. This function returns also with events; `passed` is then false, and `holds/stage.py:74` stops the stage.*
- For each part and all real c, Σ_ij|c_i||c_j||gram_ij| ≤ (1.001·tr G + 10⁻²⁹⁰)·|c|², with G its exact Gram matrix. *Contract of `_quadrature`, third line of "What `holds/merge.py` needs of them". It asks (n₁+n₂)u ≤ 10⁻⁹ for the counts of the part: test :102, because the counts there are at least as large.* It is used only for the three additions in :98, 108.
- k ≤ 1000. *Later tests: `defect/ranges.py:260`; the clause `k_value` (`checks/clauses.py:341-349`) even demands k = 48. That this k is the size of GH is tested at `final.py:481-483`.* It is used in the contract of `_quadrature` and for the second step of conclusion 2; otherwise only for amounts of size 10⁻²⁸⁹.
- (n₁+n₂+1)u ≤ 5.2·10⁻¹¹ and tr GH > 1.8·10⁻⁴, with n₁, n₂, GH as below. *Later test (`Audit/Common/Words.md`, section 4): the clauses `gramTerms_le` and `gramTrace_gt`, `checks/clauses.py:937-943`. They must hold for PASS. They read the stored counts and the stored GH, the same numbers as here, and calculate in fractions; they use nothing of this page, so there is no circle.* The trace is used for the number of modes, so for all sums over modes; both are used for the second step of conclusion 2 and for the form F₂.
- D_h = 0 on every cell that is not in the list of `_stack`. *Contract of `family_part`, third case, if R_last ≤ ϱ(1−2u).* **[warning]**: no line tests it, but this data keeps it (settled by reading, see `_stack`, Open).
- `cells` as in `_stack`; `hold_error_modes` gives a whole number J′(K) for each cell. *Caller: `holds/stage.py:61-62, 65`; J′(K) ≤ J(K) is tested there.*
- `rounding`: the three numbers of `rounding_of_columns`. *Caller: `holds/stage.py:60`. Its contract:* `rounding["Xc"]` ≥ (1+9·10⁻¹⁰)(ρ\* + 0.98·10⁻³⁰) if at least one cell has columns, where ρ\* = (Σ_K μ_K(C′−C)²)^(1/2) bounds the rounding of the stored gradients.
- `w0` is a fraction with 0 < w₀ ≤ 39/50. *Test: `final.py:252, 517`. It is read from the data by `data/read.py:1139`. The later clause `weight_le_weightMax` (`checks/clauses.py:334`, with `count/count.py:81`) demands w₀ = 39/50 exactly, so √w₀ is no tiny number.*
- `budgets` has an entry for each cell of the list. *Otherwise Python stops at :127.*
- At most 8000 cells are in the list. *Data check: `checks/data_conditions.py:335`, `checks/data_conditions.py:313-322`.*
- NumPy's matrix product and sums add rounded terms in some order. *Specification: `Audit/Common/Assumptions.md`, section 5.* Python's own sum of n numbers has a relative error ≤ (n+10)u for numbers ≥ 0. *Specification: the same page, section 8, L10; documents and source of Python 3.13.* About the eigenvalue routine nothing is assumed.
- Λ ≤ 10²³³ for the tables of the spline columns. *No line tests it; see the page of `holds/splines.py`.* For the data of the run it is true, by a reading of the real table (`LIMITS.md`, section 0 and row 29): its entries have moduli of at most 37.9, and the estimate on that page then gives Λ ≤ 3.4·10⁹. No line of the program tests this.

No range monitor runs here. It is not needed. Each e2 is 0 or > 10⁻²⁰¹ (contract of `cell_errors`, conclusion 1), so the sums and products formed from them are 0 or far above 2⁻¹⁰²². A sum of numbers ≥ 0 loses nothing by underflow. And tr GH > 1.8·10⁻⁴ by the clause `gramTrace_gt` (`checks/clauses.py:937-939`).

**Concludes.** Three outputs; the inputs are not changed. If it returns, and `range_events` is 0:

1. *errors:* for each cell K of the list
   - eb ≥ Σ_a mult(a)∫_K r Σ_h|b_h − B_h|² dr dz;
   - eX ≥ the same for ∇b_h − B′_h (forces, not generators);
   - xD ≥ the part of eX with |n| > J′(K).

   A factor 4π is not in these numbers. If `passed` is true, 0 ≤ each number ≤ its budget in the data (0 if the budget has no such entry). A NaN counts as above the budget. `models/stage.py:164-168` repeats this comparison for the numbers that the leaves use.

2. *GH:* a k×k matrix of doubles, exactly symmetric. Let G be the exact Gram matrix of the samples of g_h − S_h at the Gauss nodes (see `_quadrature`), over all cells, n₁ the largest `gram_length` and n₂ the sum of all `gram_additions` plus 3. Then for all c

   |cᵀ(G−GH)c| ≤ ((n₁+n₂+9)u·tr G + 10⁻²⁸⁹)·|c|² ≤ 5.3·10⁻¹¹·tr(GH)·|c|².

   The second step uses the clauses `gramTerms_le` and `gramTrace_gt` (`checks/clauses.py:937-943`). The test :102 alone gives (n₁+n₂)u < 10⁻⁹, which leaves no room for the last nine roundings.

3. *summary,* the numbers for the generators. Write E_T, R₂, r_X, ε_Ξ, ε_χ for `ET`, `round_Xi2`, `round_Xh`, `eps_Xi`, `eps_chi`, and δ = 90·(10⁻²⁶⁶Λ+10⁻¹⁵⁰) ≤ 10⁻³¹. For all real c:
   - N(Σ c_h(g_h−X_h)) ≤ |c|·(ε_Ξ + δ);
   - N(Σ c_h(g_h−X_h)) ≤ 1.001·((cᵀGc)^(1/2) + |c|·E_T^(1/2)) + |c|·R₂^(1/2) + |c|·δ;
   - r_X ≥ ρ\* + 0.97·10⁻³⁰, and so r_X/√w₀ ≥ ρ\*/√w₀ + δ. (This needs one cell with columns. If there is none, the spline fields are 0, and one may take δ = 0.)
   - ε_χ ≥ √w₀·ε_Ξ + r_X. `models/stage.py:160-163` tests this again in fractions, with 39/50 for w₀.

   **The bounds must be used together with r_X.** R₂ and ε_Ξ alone can be too small by the tiny amount δ, which comes from the absolute errors in `HoldSplines.columns`. Both ways of `pin_charge` contain r_X, and its surplus pays δ:
   - √w₀·N(Σ c_h(g_h−X_h)) + |c|ρ\* ≤ |c|·ε_χ;
   - √w₀·N(Σ c_h(g_h−X_h)) + |c|ρ\* ≤ √w₀·[1.001·((cᵀGc)^(1/2) + |c|·E_T^(1/2)) + |c|·R₂^(1/2)] + |c|·r_X.

   This is what `final.py:475-493` needs.

   **Full bounds.** `eps_chi`, and the matrix GH with E_T, R₂ and r_X (together the entry `pin_gram` that `holds/stage.py:71` forms), are full bounds under the assumptions above: all roundings, the losses in the decimal texts, and the loss of very small numbers (`Audit/Common/Words.md`, section 3) are contained. No user has to add an amount. For `pin_gram` this holds only in the second line as it stands: with r_X added, and with the factor 1.001, because E_T alone can be smaller than the exact tail by 10⁻³ of it (`final.py:492-493` has both); for GH in place of G conclusion 2 is needed, with its 10⁻⁹·tr GH at `final.py:485-486`.

4. *summary,* the rest.
   - `eps_b`, `eps_l`: bounds of (Σ_h N(b_h−B_h)²)^(1/2) and of (Σ_h N(∇b_h−B′_h)²)^(1/2). `eps_Xi_frobenius`, `ET_root`, `round_b`, `round_Xb`: for information. No later stage reads these six.
   - `hold_lmax`, `hold_nmax`: the largest l and |n| in the list of modes, exact. `final.py:249` and `models/stage.py:157, 174` use the first; nobody reads the second.
   - `range_events`, `range_ops`: exact sums over the six parts.
   - `above_budget` (at most ten entries), `largest_ratio`: for the reader of the report. If no budget is > 0, the maximum of an empty list stops the merge.
   - `passed`: no number above its budget, and 0 range events. *It must be true:* `holds/stage.py:74`.
   - `pin_N` = "1" for each hold and `hold_format` = true are constants. They say nothing about data. What `hold_format` promises, that the stored columns are the right ones, comes from `rounding_of_columns`: the merge needs its numbers (`holds/stage.py:60`).

**Computes.**
- eb = (Σ_a e2(K,a,0)·mult(a))·UP, eX with kind 1, xD with the modes |n| > J′(K).
- GH = (Σ gram + transposed)/2. E_T = Σ tail, R₂ = Σ `rounding2`[0], over the three parts.
- λ = 1.001 times the largest eigenvalue that NumPy gives. This is only a proposal. It is accepted if λ·I − GH is positive definite, by `positive_definite` with 100 bits.
- F₁ = (4π·Σ_KΣ_a e2·mult·UP)^(1/2) + R₂^(1/2).
- F₂ = 1.001·((λ + 10⁻⁹·tr GH)^(1/2) + E_T^(1/2)) + R₂^(1/2).
- ε_Ξ = min(F₁, F₂)·UP, ε_χ = (√w₀·UP·ε_Ξ + r_X)·UP.

**Why.** Σ_K runs over the cells of the list, Σ_a over the modes, V(b) = Σ_KΣ_a mult(a)·e2(K,a,0) for the family b, and so on. "Loses j·u" means: the held sum of numbers ≥ 0 is at least (1−ju) times the exact one. Sums lose nothing by very small numbers. The double UP is 1+9008u.

*Step 1: number of modes.* GH ≠ 0 by the clause `gramTrace_gt`. (A test here does not show it: nothing is assumed about the eigenvalue routine, so λ could be > 0 for GH = 0.) So `gram` ≠ 0 in some part, and there a block of at least 400 nodes was added; its length is at least 400·6 = 2400 times the number of modes. By :102, n₁ < 10⁻⁹·2⁵³ < 9007200 = 2400·3753. So there are at most 3752 modes. The list of modes is the same in both families.

*Step 2: conclusion 1.* The products with 1 or 2, and with "true" or "false" for |n| > J′(K), are exact. The sum over the modes loses at most 3751u. Then x·UP is rounded once: the result is ≥ (1−3751u)(1+9008u)(1−u) > 1 times the exact sum. (If x·UP is below 2⁻¹⁰²², then all sums before were exact, and RN(x·UP) ≥ x since x is a double.) With the contract of `family_part` this gives eb, eX, xD. `above` (:126-127) collects every number for which "0 ≤ number ≤ budget" is false, so also NaN. If `passed` is true, it is empty.

*Step 3: conclusion 2.* Let γ_p be the matrix `gram` of the part p, G_p its exact Gram matrix, and n₁ₚ, n₂ₚ its counts. Then G = ΣG_p.
- GH is symmetric: RN(x+y) = RN(y+x), and both entries are halved in the same way.
- The contracts of the parts give together Σ_p((n₁ₚ+n₂ₚ+8)u·tr G_p + 10⁻²⁹⁰) ≤ (n₁+n₂+5)u·tr G + 3·10⁻²⁹⁰, because n₁ₚ ≤ n₁ and n₂ₚ ≤ n₂−3.
- Write s_ij = Σ_p|γ_p,ij|. The sum at :98 starts with 0 + γ₁, which is exact; its two other additions change the entry (i,j) by at most 2.01u·s_ij. With the addition of :108 the entry (i,j) of GH differs from ½Σ_p(γ_p,ij+γ_p,ji) by at most 3.01u·½(s_ij+s_ji), and halving adds at most 2⁻¹⁰⁷⁴. The symmetric part of a matrix has the same quadratic form. By the contract of the parts Σ_ij|c_i||c_j|s_ij ≤ (1.001·tr G + 3·10⁻²⁹⁰)|c|², and the same with s_ji. Also Σ_ij|c_i||c_j| ≤ k|c|². So this costs at most (3.02u·tr G + 10⁻³⁰⁰)|c|²; the last number pays 3.01u·3·10⁻²⁹⁰ and the halving, k·2⁻¹⁰⁷⁴.
- The sum is below ((n₁+n₂+9)u·tr G + 10⁻²⁸⁹)|c|².
- *Second step.* By `gramTerms_le` (n₁+n₂+9)u ≤ κ = 5.2·10⁻¹¹ + 8u < 5.2001·10⁻¹¹. With c the unit vectors, tr G ≤ tr GH + k(κ·tr G + 10⁻²⁸⁹), so tr G ≤ (1+10⁻⁷)tr GH for k ≤ 1000. And 10⁻²⁸⁹ < 10⁻²⁰·tr GH by `gramTrace_gt`. Together below 5.3·10⁻¹¹·tr GH. In the same way GH_ii ≥ −5.3·10⁻¹¹·tr GH.

*Step 4: the splines.* Write δ₀ = 10⁻²⁶⁶Λ+10⁻¹⁵⁰ and err2(K) for the number of the values of X on K. On each cell of the list the contract of `HoldSplines.columns` bounds (Σ_h∫_K …|S_h−X_h|²)^(1/2), in the measure of N, by 0.97·err2(K)^(1/2)+δ₀. On every other cell S_h = X_h = 0, since the list has all cells with distance below ϱ and ϱ is at least the radius of the splines (`family_part`, "What the callers need beyond this"). For at most 8000 cells the triangle inequality gives
(Σ_h N(S_h−X_h)²)^(1/2) ≤ 0.97·(Σ_K err2(K))^(1/2) + 89.45·δ₀.
The sums in `family_part` and at :106 lose at most 8016u. The text loses u, or at most 2⁻¹⁰⁷⁵ for a number below 2⁻¹⁰²². So R₂^(1/2), and also the held root of the held sum, is ≥ 0.99·(Σ_K err2(K))^(1/2) − 10⁻¹⁶¹. Hence
(Σ_h N(S_h−X_h)²)^(1/2) ≤ R₂^(1/2) + 89.5·δ₀, and N(Σc_h(S_h−X_h)) ≤ |c| times this, by Cauchy's inequality over h. So the amount is below δ = 90δ₀. From Λ ≤ 10²³³: δ ≤ 90·(10⁻³³+10⁻¹⁵⁰) < 10⁻³¹.

*Step 5: the form F₁.* D_h = g_h−S_h is 0 on the cells that are not in the list. So Σ_h N(g_h−S_h)² ≤ 4π·V(X), and N(Σc_h(g_h−S_h)) ≤ |c|(4πV(X))^(1/2). The held number under the root loses at most 3751u + 7999u in the two sums, 4u for π and the roundings, and gains 9008u. The root is then at least (1−1400u) times (4πV(X))^(1/2). V(X) is 0 or > 10⁻²⁰¹ (floors, see above), so no product here is too small.

*Step 6: the form F₂.* `positive_definite` gives cᵀGHc < λ|c|² for c ≠ 0, with the double λ of :109. (A λ that is NaN stops the merge. λ = +∞ stops it, or for k = 1 gives F₂ = +∞, which claims nothing.) For one part `_quadrature` bounds the norm of Σc_h(g_h−S_h) over the cells of the part by (cᵀG_pc)^(1/2)+|c|T_p^(1/2). The squares of the three norms add up to N²; the triangle inequality in three dimensions gives
N(Σc_h(g_h−S_h)) ≤ (cᵀGc)^(1/2) + |c|·T^(1/2), T = ΣT_p.
- The held E_T is ≥ (1−10⁻³)(1−13u)T. It is 0 or ≥ 2⁻¹⁰⁰⁰, because the six parts have 0 events (contract of `_quadrature`, "Changed fields"). So its text loses only u more. As 1.001·(1−10⁻³)^(1/2) > 1.00049, we get T^(1/2) ≤ 1.001·E_T^(1/2), for the text and for the double.
- For |c| = 1: cᵀGc ≤ cᵀGHc + 5.3·10⁻¹¹·tr GH ≤ λ + 5.3·10⁻¹¹·tr GH. The held trace is at least 0.9·tr GH, because the negative entries of the diagonal are tiny (step 3) and k ≤ 1000. So the held number under the first root of F₂ is ≥ (1−2u)(λ + 8·10⁻¹⁰·tr GH) ≥ (1−2u)·cᵀGc.
- The factor 1.001 on both roots leaves more than 4·10⁻⁴ for all roundings of these terms.

*Step 7: conclusion 3.*
- *ε_Ξ.* F₁ or F₂ is multiplied by UP; two roundings and the text lose at most 4u, the root of R₂ and the last sum 3u. In F₁ the first summand needs 1400u, so 9008u is enough. Python's minimum returns one of the two numbers; if F₁ is NaN, the result is NaN and :139 stops; if only F₂ is NaN, the result is F₁. With steps 4 to 6 this gives the first line. (F₂ needs both clauses; F₁ needs only the number of modes.)
- *Second line:* steps 4 and 6 before the minimum, with 1.001 ≥ 1.
- *r_X.* The contract of `rounding_of_columns` gives r_X ≥ (1−u)(1+9·10⁻¹⁰)(ρ\*+0.98·10⁻³⁰) ≥ ρ\* + 0.97·10⁻³⁰. As √w₀ < 1 and δ < 10⁻³¹: r_X/√w₀ ≥ ρ\*/√w₀ + δ and r_X ≥ ρ\* + √w₀·δ. If no cell has columns, then X has no gradient column on any cell. The columns of the values and of the gradient are made together, for each mode with a coefficient ≠ 0 on K (`holds/splines.py:422, 447-454`). So there is no column of values either: X_h = S_h = 0 and R₂ = 0, step 4 is not needed, and one may take δ = 0.
- *ε_χ.* The texts of ε_Ξ and r_X can be larger than the doubles by u. The root of w₀, the products, the sum and the text lose at most 10u more. The factor UP stands at each of the two terms at least once, 9008u. *Very small numbers:* F₂² > λ ≥ tr GH/k > 10⁻⁷, and the first summand of F₁ is 0 or > 10⁻¹⁰¹. If cells have columns, a product below 2⁻¹⁰²² loses at most 2⁻¹⁰⁷⁴, and 9000u·r_X > 10⁻⁴³ pays all of them. If none has, R₂ = 0, and the minimum is 0 or > 10⁻¹⁰¹. So ε_χ ≥ √w₀·ε_Ξ + r_X.
- *Both ways.* √w₀·N(Σc_h(g_h−X_h)) + |c|ρ\* ≤ √w₀|c|ε_Ξ + |c|(√w₀δ+ρ\*) ≤ |c|(√w₀ε_Ξ + r_X) ≤ |c|ε_χ. The second one is the same with the second line in place of the first.

*Step 8: conclusion 4.* `eps_b`: under the root stand the numbers eb, each at least (1+9008u)(1−3752u) times its exact sum; the sum over the cells loses at most 8010u, π and the products 3u. So the root loses at most 1380u, and the factor UP behind it pays this, the roundings and the text. The missing cells have D_h = 0. `eps_l` in the same way with eX. The other numbers are whole numbers, comparisons or for information. A sum of the six numbers `range_events` ≥ 0 is 0 only if each is 0.

**Used by.** `holds/stage.py:65`, only.

**Open.**
- **[warning]** Cells at the edge of the support can be missing: see `_stack`. For such data conclusion 3 can be false, and conclusion 1 says nothing about the missing cell. The data of the run are not of this kind.
- **[warning]** Λ ≤ 10²³³: see `HoldSplines.columns` on the page of `holds/splines.py`. It is the same limit, not a new one. The data of the run keep it (`LIMITS.md`, row 29).
- **[Lean]** `merge_parts.contract` (`Audit/holds/MergeProofs.lean`) has the bounds of the three numbers of a cell, GH as computed, δ ≤ 10⁻³¹ (0 without columns), the two bounds of N, `round_Xh`, `eps_chi`, `eps_b` and `eps_l`; `merge_parts.GH.contract` (`merge.lean`) has the closeness of GH to G, `merge_parts.both.contract` the two joined inequalities (with one more assumption: r_X = 0 implies ρ\* = 0), and `merge_parts.errors.contract` (`MergeErrorsProofs.lean`) lines 93-95. `both.contract` stands in `MergeExists.lean`, which also shows that results exist. The two families have their own numbers of cells. It assumes: 10⁻¹⁰⁰ ≤ w₀ (true for w₀ = 39/50); if some stored `gram` is not 0, then 2400 times the number of modes is at most n₁ (step 1 above; from tr GH > 1.8·10⁻⁴ the theorem then has this); the properties of the parts as fields (`Fields`, `PartGram`), which for a part with several cells `part_fields_one` gives in part (next point); and that the eigenvalue number λ and all entries of GH are finite, which no line of the program tests directly. **Not** in Lean: `_stack`, `passed`, the budgets and the other entries of the summary.
- **[Lean]** *A part with several cells* (`part_fields`, `part_fields_one`, `Audit/holds/PartFields.lean`). The cells of a part are a chain: each one is a call of `_quadrature` without range events, or a cell inside R₃, which only adds to `tail`; `gram` and `tail` start at 0. A cell that reaches beyond R₃ and keeps no piece changes neither (`holds/enclosures.py:640-642`) and is left out of the chain; its e2 is 0, so D_h = 0 on it (conclusion 1 of `cell_errors`). With finite `gram` and `tail` at the end, the theorem gives `PartGram` for the held `gram`, with G the sum of the exact Gram matrices of the cells, and `Fields.Np_le`, `Fields.T_nonneg`, `Fields.tl_ge` with `Np p y` the root of the sum over the cells of the squared norms and `T p` the sum of the exact tails. It asks: at most 8000 cells and 1000 holds; at most n₂ blocks of at most n₁ columns (the counters of `holds/enclosures.py:742-743`, by reading), with (n₁+n₂)u ≤ 10⁻⁹; what `run.Contract` asks of each call (`Assumed`); and of a cell inside R₃ that its part of the squared norm is at most |y|²·Σ stored·μ (by hand, `cell_errors`, "Inside R₃"). *By hand:* `Fields.parts`, that the squared norm of Σy_h D_h is at most the sum over parts and cells of these numbers (the pieces cover the cell, `_quadrature`, *Why*, item 1; a cell that is not listed has D_h = 0). The other fields of `Fields` have their own suppliers, as above.

## Other functions

None. All four functions of the file have their section.
