# orbit/bases.py

Each scalar of a field is a finite sum Σ c_IJ·φ_I(t)·ψ_J(x), times fixed powers. This file defines the functions φ and ψ and gives their values and first three derivatives as intervals of the library Arb.
A *Hermite space* H(nl, p) has breaks b₀ < … < b_N, one positive scale s_k for each break, and two whole numbers nl, p. On each cell [b_k, b_{k+1}] its functions are polynomials of degree ≤ p+nl−2; nl of them belong to each break and carry the derivatives of order 0, …, nl−1 there.
A *B-spline space* has a list of knots with repetitions and a degree d. Two occur: the constant function on [0, 1] (knots 0 and 1, d = 0), and the space of the cut-off χ.
The results go to the tables of the stages defect, adjoint, norms, second model and projected defect (`orbit/tables.py`) and to the values of the second model (`bounds/traced_modes.py`).

**Notation.** u = 2⁻⁵³. A line number without a file belongs to this file, or to the file named last before it in the same item. All arithmetic here is with whole numbers, exact fractions or Arb intervals; no double is rounded except where it is said. That an Arb interval contains the exact result is the specification `Common/Assumptions.md`, section 5; that fractions are exact, section 6.

## `degree_of` (lines 46-48)

The whole number p+nl−2, for a Hermite space. This is the largest degree of its functions on a cell (`hermite_exact`, item 3), and one less than their number on a cell. It does not test the kind of the space. *Caller: `bounds/traced_modes.py:217`, the only one, after the test :216 that the space is Hermite.* It compares the number with the stored degree.

## `dimension` (lines 57-61)

The number of functions of a space: N(p−1)+nl for a Hermite space with N cells, and (number of knots)−d−1 for B-splines. For the first formula: function number i of cell k has the number k(p−1)+i with 0 ≤ i ≤ p+nl−2, so the last one is N(p−1)+nl−1. A space of another kind stops the call (`kind`). *Used at* `orbit/polynomials.py:153`, only for the space of χ, to test the number of its coefficients. The reader of the data has its own function for Hermite spaces (`data/read.py:133-136`).

## `band_width` (lines 64-68)

The number of functions of the space that live on one cell: p+nl−1 for a Hermite space, d+1 for B-splines. A space of another kind stops the call. *Used at* `orbit/defect_program.py:375` for the shape of the coefficient array. It must be the number of columns of the table of the same space. It is: `hermite_values` returns p+nl−1 entries for each derivative, and `constant_values` returns one, which is d+1 for d = 0.

## `locate_cell` (lines 71-83)

For an interval [a, b] it returns three whole numbers: the number c of the cell of the space that contains it, the number of the first function that lives on this cell, and the number of these functions **minus one**.
*Test (:75):* c is the last index with knot_c ≤ a, and knot_c ≤ a < b ≤ knot_{c+1} must hold. All comparisons are between doubles and exact. "Not a number" fails; a below the first knot fails; a ≥ the last knot raises an index error. So if the call returns, [a, b] lies in one cell of positive length.
*Values:* Hermite space: c, c(p−1), p+nl−2. B-splines: c, c−d, d; here the second test (:81) demands d ≤ c ≤ (number of knots)−d−2, so that the d+1 functions exist.
*Assumption:* the knots do not decrease; otherwise the search means nothing. *Hermite: data check `data/read.py:143-149`. χ: test `orbit/cell_grid.py:110-117` and data check `data/read.py:563-574`.* The numbering of the functions is that of `hermite_values`.
*Used by* `orbit/tables.py:96` and `orbit/polynomials.py:158` (first value), `orbit/cell_grid.py:149`. The last one stores all three; of these the first is read at `orbit/defect_program.py:328-329` and `adjoint/adjoint_defect.py:133`, the second at `orbit/defect_program.py:376-377`. Nobody reads the third.

## `cell_of` (lines 86-97)

For the breaks f₀ < f₁ < … of a finer mesh it returns an array with one whole number for each cell [f_i, f_{i+1}]: the number of the cell of the space that contains it. *Test (:92-96):* for each i the number c lies between 0 and N−1, and end_c ≤ f_i and f_{i+1} ≤ end_{c+1}. All comparisons are exact. "Not a number" as a break f_i, or as an end that is compared, makes one of them false and stops the call. An end that no cell needs is not looked at; the callers' lists of ends are tested before (`data/read.py:143-149, 124-128`). If there is no cell, the result is an empty array. The test also passes for a cell with f_{i+1} ≤ f_i; the callers give sorted breaks without repetition.
*Assumption:* the space is Hermite, so that its second entry is the list of breaks. *Callers: `bounds/traced_modes.py:216-218` and `bounds/cell_polynomials.py:212-214`, both after a test of the kind.* These are the only callers. Each multiplies the result by p−1 to get the number of the first function on the cell; this fits `hermite_values`.

## `exact` (lines 100-102)

The exact rational value of a double. Infinity and "not a number" raise an error, so such a number in the breaks or scales of a space stops the program here at the latest. *Used at* :141 and :199-205. All arguments are Python or NumPy doubles; the conversion at the start of the line changes nothing for them.

## `normaliser` (lines 132-141)

For whole numbers k ≥ 0, α ≥ 0 let P_k be the Jacobi polynomial of degree k with both parameters α, and
h_k = ∫₋₁¹ (1−y²)^α P_k(y)² dy = 2^{2α+1}·((k+α)!)² / ((2k+2α+1)·k!·(k+2α)!).
The function returns one double c_k as an exact fraction: the middle of an Arb interval for h_k^{−1/2}, computed with 300 bits and turned into a double.
*What the callers need.* The number c_k is part of the **definition** of the basis (`hermite_exact`, item 2). So it need not be close to h_k^{−1/2}. It must be the same number everywhere, and the same as in the format of the data, because the stored coefficients refer to it. *Test: `checks/clauses.py:875-885` compares c_k with the stored table, exactly, for nl = 0, 1, 2, 3 (α = 2nl) and k = 0, …, 47.* This is enough where p+nl−2 ≤ 48, because k ≤ p−nl−2 = (p+nl−2)−2nl ≤ 46 for nl ≥ 1. *Data check: `defect/ranges.py:51`, run for the state, the surrogate, the tangents, forces and adjoints (:298-303). For fields, nl = 0 does not occur (`data/field_guards.py:31-32`).* The other fields are not tested for this size; their constants with k ≥ 48, if there are any, are compared with nothing. For them the basis is what this program computes. The file `holds/fields.py:43-54` forms the same constants a second time, by the same formula.
*Used at* :172 and `checks/clauses.py:880`.

## `hermite_exact` (lines 165-177)

**Assumes.**
- nl and p are whole numbers, 0 ≤ nl ≤ 3 and p ≥ nl+1. *Data check: `data/read.py:143-149` (called at :156 and :165), and :124 for the fields of the second model; the entries are integers by :116. For the potentials p is replaced at :595-599, 624-625 by one common number, which is at least the p of each velocity scalar; so p ≥ nl+1 stays true.*
- The Python package for Arb computes with exact fractions and polynomials without error. *Specification: `Common/Assumptions.md`, section 8, N6: fractions, polynomials with fractions as coefficients, and the inverse of a matrix of fractions.*

**Concludes.** One output, a list of p+nl−1 polynomials with rational coefficients on −1 ≤ y ≤ 1. It is stored under (nl, p); later calls return the same list, and nobody changes it (its only caller takes derivatives, which are new objects). If the call returns:
1. *The first nl places*, a = 0, …, nl−1: a polynomial v_a of degree ≤ 2nl−1. For all o < nl: v_a^{(o)}(−1) = 1 if o = a and 0 otherwise, and v_a^{(o)}(1) = 0.
2. *The places nl+k*, k = 0, …, p−nl−2: c_k·(1−y²)^{nl}·P_k(y), with P_k and c_k from `normaliser` for α = 2nl. The degree is exactly 2nl+k. At y = ±1 it vanishes to order exactly nl.
3. *The last nl places*, a = 0, …, nl−1: a polynomial v′_a of degree ≤ 2nl−1. For all o < nl: v′_a^{(o)}(1) = 1 if o = a and 0 otherwise, and v′_a^{(o)}(−1) = 0. So all functions have degree ≤ p+nl−2.
4. Reflection y → −y: v_a(−y) = (−1)^a·v′_a(y), and place nl+k gets the factor (−1)^k.
5. At y = −1 place number I < nl vanishes to order exactly I, and all later places vanish to order at least nl. (`bounds/traced_modes.py` uses this at t = 0.)

For nl = 0 there are only the places of item 2; for p = nl+1 there are none of them.

**Computes.** Exact fractions only. The polynomials v and v′ come from the inverse of the 2nl × 2nl matrix of the end conditions (`jets`). P_k = 2^{−k}·Σ_{i≤k} C(k+α, i)·C(k+α, k−i)·(y−1)^{k−i}(y+1)^i (`jacobi`). Then `test_symmetries` tests the end values in items 1-3 for all places and orders < nl, the bound p+nl−2 for the degrees, and item 4. All these tests are exact. A failure stops the call and stores nothing.

**Why.** The end values, the bound for all degrees, and item 4 are tested. The sharper degrees in items 1 and 3 hold because these polynomials have 2nl coefficients. Item 2: P_k has degree k, since its leading coefficient 2^{−k}·C(2k+2α, k) is not 0; P_k(±1) ≠ 0, since only i = k or i = 0 is left there; and c_k ≠ 0. Item 5 follows from the end values. ∎

**Used by.** `hermite_arb` (:186), and through it `hermite_values`. The pages of `bounds/traced_modes.py` and `bounds/cell_polynomials.py` rely on items 1-5.

**Open.** Nothing.

## `hermite_values` (lines 195-211)

**Assumes.**
- The space is a Hermite space with nl, p as in `hermite_exact`, with finite breaks that strictly increase, and with finite scales > 0. *Data check: `data/read.py:143-149` (called at :156, :165) and :124-128; the x spaces are cut in half at :166-173, which keeps this. An infinite scale stops in `exact`.*
- `cell` = k is the number of a cell of the space, 0 ≤ k < N. *Caller: `orbit/tables.py:96` takes it from `locate_cell`; `bounds/traced_modes.py:291` computes (μ−d)/(p−1), and by :216-218 there μ = k(p−1)+d with k from `cell_of`.*
- `t` is an Arb interval that contains the point τ. *Caller: `orbit/tables.py:169` and `bounds/traced_modes.py:304, 333` pass the intervals of the nodes.* The point need not lie in the cell; then the polynomials of the cell are meant.
- Arb: each result contains the exact result for all points of the arguments. *Specification: `Common/Assumptions.md`, section 5.*

**Concludes.** One output: four lists for the derivatives of order o = 0, 1, 2, 3, each with p+nl−1 Arb intervals. Put h = (b_{k+1}−b_k)/2 and y(t) = (t−b_k)/h − 1. Define on the cell k
- φ_a(t) = (h/s_k)^a·v_a(y(t)) for a = 0, …, nl−1 (first nl places),
- φ_{nl+j}(t) = place nl+j of `hermite_exact` at y(t), for j = 0, …, p−nl−2,
- φ_{p−1+a}(t) = (h/s_{k+1})^a·v′_a(y(t)) for a = 0, …, nl−1 (last nl places).

Entry i of list o contains the o-th derivative of φ_i with respect to t, at τ. This holds for every working precision; a low one only makes the intervals wider. No bound for the width is concluded. Nothing is changed, except that `hermite_arb` stores its polynomials.

*What this means for the numbering.* Place i of cell k is function number k(p−1)+i of the space. The last nl places of cell k are the first nl places of cell k+1, and they fit together: function number k(p−1)+a has at b_k the derivative of order a equal to s_k^{−a} and the other derivatives of order < nl equal to 0, from both sides. So for nl ≥ 1 each function of the space has nl−1 continuous derivatives (for nl = 0 it can jump at a break), and a stored coefficient of place a is the derivative of order a at the break times s^a. *That the stored coefficients are meant in this way is the format of the data; the program defines it here.*

**Computes.** With all numbers as Arb intervals: h, y; the factors; and derivative = (o-th derivative of the polynomial at y) · (factor/h^o). The polynomials and their derivatives are formed exactly and then turned into Arb polynomials with 300 bits (`hermite_arb`).

**Why.** Chain rule with dy/dt = 1/h; each step encloses. For the end values: the a-th derivative of φ_a at b_k is h^{−a}·(h/s_k)^a = s_k^{−a}, and the same at the right end with s_{k+1}. ∎

**Used by.** `orbit/tables.py:98` and `bounds/traced_modes.py:291`, both with 300 bits (`orbit/tables.py:168`, `bounds/traced_modes.py:284`).

**Open.** Nothing.

## `constant_values` (lines 214-216)

The value 1 and the derivatives 0, 0, 0 of the constant function, as exact Arb numbers, in the same form as the result of `hermite_values` with one function. *Used at* `orbit/tables.py:101`, after the test :99 that the space is the B-spline space of degree 0 with the knots 0 and 1. All other B-spline spaces are refused there.

## Other functions

| function | lines | |
|---|---|---|
| `is_hermite` | 41-43 | glue: is the description a list of five entries that begins with a text? Used at `bounds/traced_modes.py:159, 161, 216, 289` |
| `kind` | 51-54 | glue: the first entry of a space; another name than the two known ones stops the call |
| `jets` | 105-117 | part of `hermite_exact`: the 2nl end polynomials from an exact inverse matrix; none for nl = 0 |
| `jacobi` | 120-129 | part of `hermite_exact`: the polynomial P_k, exact |
| `test_symmetries` | 144-162 | part of `hermite_exact`: exact test of end values, degree and reflection |
| `hermite_arb` | 180-192 | part of `hermite_values`: the same polynomials and three derivatives as Arb polynomials with 300 bits; stored under (nl, p) |
