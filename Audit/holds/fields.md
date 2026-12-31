# holds/fields.py

Small tools for polynomials on [−1,1], used by `holds/enclosures.py` and `models/cell_models.py`:
- the table that writes the basis functions of the orbit mesh as sums of Legendre polynomials P_0, P_1, …;
- the matrix of the derivative for sums of Legendre polynomials;
- the values P_0(x), …, P_{n−1}(x) at given doubles, on the card.

**State.** Every contract has its proof. Nothing is open.

The results are intermediate; no number of this file goes into a summary. u = 2⁻⁵³. `:25` is a line of the file named last before it, or of this file. L3 and L5 are entries of `Common/Assumptions.md`, section 8.

## `hermite_legendre_table` (lines 58-76)

**Assumes.**
- nl is 2 or 3 and p ≥ nl+1 (whole numbers). *Caller: `holds/enclosures.py:256`, for nl = 2 and nl = 3. There p is the order of the mesh basis of the orbit fields. Data check: `data/read.py:143-149`, called at :156 and :165, demands p > nl for each space; it runs for every force and generator (`defect/reader_check.py:86`). For p < nl+1 there would be more functions than columns, and NumPy would stop with an error.*
- p + 1 ≤ 48. *Data check: `checks/data_conditions.py:239`.* This only limits the size of the numbers.
- FLINT computes with rational numbers and polynomials exactly, and an Arb ball contains the exact value. *Specification: `Common/Assumptions.md`, section 5.*
- `float` of the midpoint of a ball is the nearest double. *Specification: L3; source of python-flint 0.9.0 and documents of FLINT.*

**Concludes.** One output, an N×N table T of doubles, N = p+nl−1. Nothing else is changed, except that the table is kept and given again at the next call with the same numbers. So nobody may write into it; the only caller copies it to the card.
Define N polynomials β_0, …, β_{N−1} of degree ≤ N−1:
- *vertex functions, left:* for j = 0..nl−1 the polynomial of degree < 2nl whose derivative of order j at −1 is 1, and whose other derivatives of order < nl at −1 and at 1 are 0. They are the first nl functions;
- *bubbles:* for κ = 0..p−nl−2 the function c_κ·(1−x²)^nl·Q_κ(x), with Q_κ the Jacobi polynomial of degree κ with both parameters 2nl, and c_κ the double that comes from the inverse root of h_κ = ∫(1−x²)^{2nl}Q_κ² dx over [−1,1], computed with 300 bits and then rounded. The double c_κ is taken as an exact number, so β is exactly defined. It is not lost as a very small number: c_κ lies between 0.15 and 1.22 for p ≤ 47 (a separate calculation with the formula below);
- *vertex functions, right:* the same as on the left, with −1 and 1 exchanged. They are the last nl functions.

Let β_j = Σ_i t_ij P_i with exact rational t_ij. Then for all i, j: T_ij = 0 if t_ij = 0, and |T_ij − t_ij| ≤ 1.01u·|t_ij| otherwise.

**What the caller needs beyond this:** the coefficients in the data files belong to the same functions, in the same order. This is so. `orbit/bases.py:105-177` defines the basis by the same formulas, with the same precision of 300 bits for c_κ; I compared them line by line. The clause `bubbleConstants_eq` (`checks/clauses.py:875-885`) compares the constants stored with the data to those of `orbit/bases.py`, exactly. It does not look at this file. If the two computations of c_κ differed in the last place, that is by 2u, the caller would still pay it: its allowance is 10⁻¹³ (`holds/enclosures.py:332`).

**Computes.** The vertex functions from the exact inverse of a matrix of whole numbers. The bubbles from the finite sum for Jacobi polynomials, and
h_κ = 2^{4nl+1}·((κ+2nl)!)² / ((2κ+4nl+1)·κ!·(κ+4nl)!).
Then for each function, from the highest degree down: divide the leading coefficient by that of P_i, subtract. All in rational numbers. Only the result is rounded, once.

**Why.** The test :75 says that nothing is left after the subtraction of all P_i, so the exact coefficients are right. The conversion goes through a ball with 300 bits, whose midpoint is off by at most 2⁻²⁹⁰ relative; then comes one rounding. No coefficient is so small that this fails: by a separate exact calculation for p ≤ 47 all t_ij ≠ 0 lie between 6·10⁻⁴ and 5.9 in modulus. What the error bound needs is weaker, 2⁻¹⁰⁰⁰ ≤ |t_ij| ≤ 2¹⁰⁰⁰, and is proved in Lean without that calculation (`table_range`): a fixed whole number times t_ij, or times t_ij·2^κ/c_κ, is whole. The caller tests that the table entries ≠ 0 are > 10⁻²⁰ (`holds/enclosures.py:264`). The formula for h_κ is the known norm of Jacobi polynomials.

**Used by.** `holds/enclosures.py:256`, only.

**Open.** Nothing.

## `derivative_matrix` (lines 79-84)

Exact. It gives the n×n matrix D with D_kj = 2k+1 for j = k+1, k+3, k+5, … < n and 0 elsewhere. If f = Σ_j f_j P_j with degree < n, then f′ = Σ_k (Σ_j D_kj f_j) P_k, because P_j′ = Σ (2k+1)P_k over k = j−1, j−3, … ≥ 0. All entries are small whole numbers, so the doubles are exact. The only assumption is that n is a whole number ≥ 0. *Caller: `holds/enclosures.py:268`, n = p+2 ≤ 49 (data check `checks/data_conditions.py:239`).* The caller uses D and its powers up to the second.

## `_legendre_values` (lines 87-95)

It is used under the name `legendre_values` (:98). This is the same function, run with the watcher of the range monitor off; the number test :94 counts all the same.

**Assumes.**
- x is a real array of doubles, and 1 ≤ n ≤ 1000. *Callers: `holds/enclosures.py:688, 689` with n ≤ 13, because d ≤ 12 (`checks/data_conditions.py:306`); :710 with n = p+2 ≤ 49 (`checks/data_conditions.py:239`); `models/cell_models.py:265` with n ≤ 101 (test `models/cell_models.py:303`).* No assumption on the size of x is needed.
- Sum, difference and product of arrays are rounded once. The quotient of an array by a number of Python has two roundings. *Specification: `Common/Assumptions.md`, section 5; for the quotient L5; source of PyTorch 2.9.1.*
- The number test :94 counts no event. *Demanded for `holds/enclosures.py` at `holds/merge.py:155` with `holds/stage.py:74`; for `models/cell_models.py` at `models/stage.py:201`; for both at `final.py:241-243`.* An event does not stop the call itself.

**Concludes.** One output, an array p with one more axis of length n; x is not changed. Read x as the exact double. Let T_k be the Chebyshev polynomial and A = max(|x|,1), a = A+√(A²−1), so that T_k(A) = (a^k+a^{−k})/2 ≤ a^k.
If all entries p_0, …, p_{n−1} for this x are finite, then for all k < n:
1. |p_k − P_k(x)| ≤ 4.1·k(k−1)·u·T_k(A);
2. |P_k(x)| ≤ T_k(A);
3. p_k is 0 or has modulus ≥ 2⁻⁴⁰⁰.

If an entry is NaN or infinite, nothing is claimed for this x. The number test does not see NaN or infinity. The stage `holds` has own tests: the local coordinates at `holds/enclosures.py:707` (a NaN fails), and the result e2 at `holds/merge.py:62`. For `models/cell_models.py` see its page.

*This is what the callers use* (in Lean the last part of `_legendre_values.contract`; like 1 to 3 it speaks of an x whose entries p_0, …, p_k are finite). For |x| ≤ 1+10⁻⁶ and k ≤ 48 one has T_k(A) ≤ 1.0024; for |x| ≤ 1+2·10⁻⁵ and k ≤ 100 one has T_k(A) ≤ 1.21, so the error is at most 5u·k(k−1). On larger x the error is relative to the bound a^k, which `_majorants` uses for the size of P_k.

**Computes.** Exactly: P_0 = 1, P_1 = x, k·P_k = (2k−1)x·P_{k−1} − (k−1)·P_{k−2}. Held:
p_k = [RN(RN(RN((2k−1)x)·p_{k−1}) − RN((k−1)·p_{k−2}))]/k, with two roundings in the division by k.

**Why.** Take one x for which all entries are finite. T_m and U_m are the Chebyshev polynomials of first and second kind, U_{−1} = 0; T_m(A) is written T_m. For k ≤ 1 there is no rounding and nothing to prove except 3. So let n ≥ 3 and 2 ≤ k ≤ n−1 ≤ 999.

*Step 1: finite and not tiny.* The number test :94 sees every entry of p, also p_1 = x; an entry that is not 0 and below 2⁻⁴⁰⁰ is an event (`need` with `smallest_nonzero` in `Audit/arith/range_monitor_torch.md`). This is conclusion 3. An intermediate result that is infinite or NaN makes p_k infinite or NaN (∞·0 is NaN, and ∞ minus anything is ±∞ or NaN). So all intermediate results are finite. A product with a factor 0 is exactly 0. Otherwise a = RN((2k−1)x) has modulus ≥ 2⁻⁴⁰⁰, b = RN(a·p_{k−1}) ≥ 2⁻⁸⁰⁰, c = RN((k−1)p_{k−2}) ≥ 2⁻⁴⁰⁰. So b and c are whole multiples of 2⁻⁸⁵², and b−c is 0 or ≥ 2⁻⁸⁵². The quotient by k ≤ 999 stays above 2⁻⁸⁶³. Everything is far above 2⁻¹⁰²², so each rounding is a factor 1+ε with |ε| ≤ u, and λ(p_k) = 0 (`Common/Words.md`, section 3).

*Step 2: the recurrence without rounding.* Let numbers y satisfy k·y_k = (2k−1)x·y_{k−1} − (k−1)·y_{k−2} for k > i. Put r_k = (k−1)/k and d_k = x·y_{k−1} − y_{k−2}. Then y_k = x·y_{k−1} + r_k·d_k and d_{k+1} = x·y_k − y_{k−1} = (x²−1)·y_{k−1} + x·r_k·d_k. As a matrix: (y_k, d_{k+1}) = R·D_k·(y_{k−1}, d_k), where R has the rows (x, 1) and (x²−1, x), and D_k is diagonal with entries 1, r_k.
- R^m has the rows (T_m(x), U_{m−1}(x)) and ((x²−1)U_{m−1}(x), T_m(x)). This follows by induction from T_{m+1} = xT_m + (x²−1)U_{m−1} and U_m = xU_{m−1} + T_m.
- D_k = r_k·I + (1−r_k)·E, where E is diagonal with entries 1, 0. Both weights are ≥ 0 and have the sum 1. So a product of matrices R·D_k is a mean, with weights ≥ 0 and sum 1, of products of powers of R with E between them.
- Sizes: |T_m(x)| ≤ T_m. |U_{m−1}(x)| ≤ m·T_{m−1}: for x = cos φ it is a sum of m numbers e^{i(m−1−2j)φ}, for |x| = cosh τ it is up to sign the sum of cosh((m−1−2j)τ), j = 0..m−1. And T_iT_j = (T_{i+j}+T_{|i−j|})/2 ≤ T_{i+j}, because T_j = T_j(A) grows with j.

*Step 3: conclusion 2.* For P start at (y_0, d_1) = (1, 0); this is right, since r_1 = 0 and P_1 = x. The first component of a product of powers of R with E between them, applied to (1, 0), is a product of numbers T_{m_i}(x) with Σm_i = k. Its modulus is ≤ T_k. So |P_k(x)| ≤ T_k.

*Step 4: how an error grows.* Let g_k be the solution for k > i with g_i = 1, g_{i−1} = 0. Before step i put y_{i−1} = 0, r_i·d_i = 1: this gives y_i = 1. So g_k is the first component of R·D_k·…·R·D_{i+1}·R applied to (0, 1): a mean of products U_{m_1−1}(x)·T_{m_2}(x)·…, with Σm_i = k−i+1. Therefore |g_k| ≤ m_1·T_{m_1−1}·T_{m_2}·… ≤ (k−i+1)·T_{k−i}.

*Step 5: the error of one step.* Write e_i = p_i − P_i(x), X = (2i−1)x·p_{i−1}, Y = (i−1)·p_{i−2}, and i·p_i = X − Y + i·δ_i. Then i·p_i = (X(1+ε₁)(1+ε₂) − Y(1+ε₃))(1+ε₄)(1+ε₅)(1+ε₆); ε₅, ε₆ belong to the division (L5). Suppose |e_j| ≤ 4.6·10⁻¹⁰·T_j for all j < i. With A·T_{i−1} ≤ T_i this gives |X| ≤ (2i−1)(1+10⁻⁹)T_i, |Y| ≤ (i−1)(1+10⁻⁹)T_i and |X−Y| ≤ |iP_i(x)| + (3i−2)·4.6·10⁻¹⁰·T_i ≤ i(1+1.4·10⁻⁹)T_i. So
i·|δ_i| ≤ u·T_i·(1+2·10⁻⁹)·[2(2i−1) + (i−1) + 3i] = (8i−3)·u·T_i·(1+2·10⁻⁹); the factor also pays all products of two or more ε.

*Step 6: the sum.* e_0 = e_1 = 0, and e satisfies the recurrence of step 2 with δ_i added in step i. So e_k = Σ_{i=2}^{k} δ_i·g_k (g belongs to i), and
|e_k| ≤ u(1+2·10⁻⁹)·T_k·Σ_{i=2}^{k}(8i−3)(k−i+1)/i ≤ 4k(k−1)·u(1+2·10⁻⁹)·T_k,
because Σ_{i=2}^{k}8(k−i+1) = 4k(k−1) and the part with −3 is ≤ 0. This is below 4.1·k(k−1)u·T_k, and for k ≤ 999 below 4.54·10⁻¹⁰·T_k. So the supposition of step 5 holds for all steps, one after the other, and conclusion 1 is proved.

*The two numbers for the callers:* T_48(1+10⁻⁶) = 1.00231, T_100(1+2·10⁻⁵) = 1.2068, and 4.1·1.2068 = 4.95.

A small separate test with exact fractions (75 points, k ≤ 60) found at most 0.97 in place of 4.1.

**Used by.** `holds/enclosures.py:688, 689, 710`; `models/cell_models.py:265`.

**Open.** Nothing.

## Other functions

| function | lines | kind | what |
|---|---|---|---|
| `set_device` | 21-24 | never called | would change the card on which the arrays of this file are made; without it this is the current card of the process |
| `to_card` | 27-30 | glue | copies an array to the card as doubles or in a given type; exact, because no caller gives a type that is narrower than the numbers |
| `_vertex_functions` | 33-40 | part of `hermite_legendre_table` | the 2nl vertex functions, as exact inverse of the matrix of the derivatives of 1, x, x², … at −1 and 1 |
| `_bubble` | 43-54 | part of `hermite_legendre_table` | bubble number κ with the factor c_κ |
