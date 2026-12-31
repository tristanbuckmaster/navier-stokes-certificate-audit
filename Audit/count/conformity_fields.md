# count/conformity_fields.py

This file makes two polynomial velocity fields with a pressure and computes their boundary data on any side and at any corner of the mesh.
The coefficients are random fractions. The data are Arb balls.
`count/conformity_maps.py` uses them to test the matrices that take the unknowns of the mesh to the boundary data of a cell.
**This is evidence only. No bound of the program rests on this file.** One field does not determine a matrix (page of `count/conformity_maps.py`, section `ball_map_holds`, "What 2 does not give").
The proof below is by hand (29 December 2026). A second reader did it again from the source on the same day and corrected (c), (e), the use of 0⁰ and the paragraph "What the caller needs". The program was not run and no data file was opened.

Notation is that of the page of `count/conformity_maps.py`: names (segment, slot) and (corner, slot), t = 0 for the mode n = 0 and t = 1 for n ≠ 0. δ is the unit of length. P_l is the Legendre polynomial of degree l on [−1, 1].

## `TraceFields.data` (lines 70-74)

It includes `TraceFields.__init__` (46-60), `TraceFields.legendre` (62-68), `TraceFields._corner` (76-78), `TraceFields._side` (80-97) and the five helpers at lines 9-39.

**Assumes.**
- δ > 0 is an exact fraction. *Caller: `count/conformity.py:56, 59`, the fraction of the double `mesh.unit`; positive by conclusion 4 of `Quadtree` (`Audit/cells/mesh.md`).*
- `key` is a segment ("R", r, z₋, z₊) or ("Z", z, r₋, r₊) with whole numbers, lower end < upper end, or a corner (r, z). *Caller: `count/conformity_maps.py:86, 97`. The names are those of the tables of the numbering (`count/conformity.py:137-147`) and of `local_slots`. All come from `Quadtree.sides` and `Quadtree.box_units` (`Audit/cells/mesh.md`), which give this.*
- t is 0 or 1. *Caller: `count/conformity_maps.py:122`.*
- q ≥ 0 is a whole number. *Caller: `count/conformity.py:59`, the q of the mesh; `cells/gauge.py:105` tests q ≥ 3 in the block 0, which is always a level of this stage.* No upper limit has to be assumed: if q is too large for the helper `_restrict`, the call stops with an error, see "Why", (e).
- Fractions and polynomials with fractions as coefficients are exact. *Specification: `Audit/Common/Assumptions.md`, section 8, N6.* Also 0⁰ = 1 for fractions; it is used on r = 0 and z = 0. *Specification: python-flint 0.9.0 calls `fmpq_pow_fmpz`. The FLINT documents say 0⁰ = 1 for `fmpq_pow_si`; for `fmpq_pow_fmpz` they do not mention it, but its present source gives 1. Both were read through a web tool that summarises.*
- An Arb ball contains the exact result. *Specification: `Audit/Common/Assumptions.md`, section 5.* The caller works with 400 bits (`count/conformity.py:58`, `count/conformity_maps.py:115`). This only decides how small the radii are.

**Concludes.** One output, a list of Arb balls. The two stores of the object get new entries; an entry is never changed afterwards. For each t there is **one** field (v_r, v_θ, v_z, p) and one function ψ, all polynomials in r and z, such that for every key:
1. *Segment.* The list has 6q+5 balls for "R" and 6q+8 for "Z". Ball number s contains the datum in slot s: the moments ∫ f·p_l along the segment, with p_l = ((2l+1)/λ)^(1/2)·P_l, λ the length. The order is

   | | largest l (the smallest is 0) | f on "R" | f on "Z" |
   |---|---|---|---|
   | velocity | q on "R", q+1 on "Z" | v_r, then v_θ, then v_z | the same |
   | derivatives | q | ∂_r v_θ, then ∂_r v_z | r·∂_z v_r, then r·∂_z v_θ |
   | pressure | q−1 | p | r·p |

2. *Corner.* The four balls contain v_r, v_θ, v_z, ψ at this point.
3. *Rules for t = 0.* ∂_zψ = −r·v_r and ∂_rψ = r·v_z. On r = 0: ψ = v_r = v_θ = 0. On z = 0: ψ = v_θ = v_z = ∂_z v_r = 0.
4. *For t = 1* the components v_r, v_θ, v_z, p are four polynomials without a relation, and ψ = 0.

*What the caller needs.* 1 and 2 with one field for all keys: then the data of a whole side and of its two halves belong to the same functions f, so the relation y = T°x (page of `cells/skeleton_maps.py`, `GaugedNumbering._cell_map`, conclusion 3) holds for them. For t = 0 a row that is tested also needs that the data without a number are 0 or are given by ψ. That is 3: for v_θ, v_z, ψ and ∂_z v_r on z = 0, for ψ at a corner on the axis, and for the lowest moment of the normal velocity. (In the numbering that is tested nothing is deleted, `cells/skeleton.py:167-168`.) So a right row passes the test.
*On the axis* v_z, p and the derivatives have no number either, and for these fields they are not 0. This does no harm: only the rows of the axis itself would need them, and these are `unused` and not tested (`count/conformity_maps.py:90`). A half of a Z-side that begins on the axis takes only ψ from the corner there.
*Not claimed:* that the radii are small; that the field is smooth on the axis for t = 1, or even in p for t = 0. The caller does not need it.

**Computes.** The coefficient of a term is ±c/(7^a·5^b), c a whole number from 1 to 99. The random numbers have the fixed start 5.
- t = 0: ψ has the terms r^(a+2)·z^(2b+1), v_θ the terms r^(a+1)·z^(2b+1), with 0 ≤ a ≤ q+3 and 0 ≤ b ≤ ⌊q/2⌋+2. v_r = −(∂_zψ)/r and v_z = (∂_rψ)/r. p has the terms r^a·z^b with 0 ≤ a, b ≤ q+3.
- t = 1: v_r, v_θ, v_z, p have the terms r^a·z^b with 0 ≤ a, b ≤ q+3.
- Segment from αδ to βδ: put the fixed coordinate into f. This leaves a polynomial g in one variable x. On "Z" it is multiplied by x = r for the last three functions. Then I = ∫ g(x)·P_l((2x − (α+β)δ)/((β−α)δ)) dx as a fraction, from the antiderivative at both ends. The ball is (ball of I)·(ball of (2l+1)/λ)^(1/2).
- Corner: the value as a fraction, then a ball.

**Why.**
- (a) *The derivatives and the division by r.* A term c·r^i·z^j gives c·i·r^(i−1)·z^j and c·j·r^i·z^(j−1); terms with i = 0 or j = 0 are left out. The division by r lowers i by 1. In ∂_zψ one has i ≥ 2, in ∂_rψ i ≥ 1. So no exponent is negative, and v_r, v_z are polynomials with ∂_zψ = −r·v_r, ∂_rψ = r·v_z.
- (b) *Rule 3.* All terms of ψ and v_θ have an odd power of z. ∂_r and the division by r keep this, so it holds for v_z. In v_r the powers of z are even, so in ∂_z v_r they are odd. An odd power is at least 1, hence these four vanish for z = 0. The powers of r are ≥ 2 in ψ and ≥ 1 in v_r and v_θ, hence these vanish for r = 0.
- (c) *The lowest moment.* Let ψ₋, ψ₊ be ψ at the lower and upper end. On "R": ∫ r·v_r dz = −(ψ₊ − ψ₋), and r is constant. On "Z": ∫ r·v_z dr = ψ₊ − ψ₋. Let m₀, m₁ be the moments 0 and 1 of the normal velocity, which have no weight r. On "R" ∫ v_r dz = λ^(1/2)·m₀. On "Z" r = r_c + (λ/2)·P₁ with the middle r_c, so ∫ r·v_z dr = r_c·λ^(1/2)·m₀ + λ·(λ/12)^(1/2)·m₁. These are the formulas from which `GaugedNumbering._flux` computes m₀; on "Z" it needs m₁ too (page of `cells/skeleton_maps.py`).
- (d) *Order and number.* The tables at :56-58 name the functions in the order above, and the loop :89 joins them with the numbers of moments at :86-87. The sum is 3(q+1)+2(q+1)+q = 6q+5 for "R" and 3(q+2)+2(q+1)+q = 6q+8 for "Z". The argument of P_l runs from −1 to 1 when x runs from αδ to βδ. `len(key)` tells a corner (2) from a segment (4).
- (e) *Room for the coefficients.* The helper `_restrict` has 20 places, for the powers 0 to 19 of the free variable. The highest power of z in all functions used is 2⌊q/2⌋+5 (in ψ and v_θ). The highest power of r is q+4 (in v_r and v_θ, t = 0; ψ is only used with r fixed). Both are ≤ 19 exactly for q ≤ 15. For q ≥ 16 and t = 0 every kind of key has a function with a higher power: the index lies outside the list, and Python stops with an error. For t = 1 all powers are ≤ q+3, so this happens from q = 17 on, and q = 16 is still right. Since no exponent is negative, no coefficient can go to a wrong place. In the run q ≤ 7: `cells/cell_geometry.py:299` demands Q ≥ q+2 for each cell, and the smallest Q is 9 (`LIMITS.md`, section 0).
- (f) *Balls.* I and the corner values are exact fractions. Then come only operations of Arb: fraction to ball, quotient, root of a positive number, product. Each contains the exact result.
- (g) *One field.* The polynomials are made once, in `__init__`. The stores are addressed by (key, t) and (l, α, β), and q and δ are fixed for the object. Several processes have copies of the same object. ∎

**Used by.** `ball_map_holds`, `count/conformity_maps.py:86, 97`. The object is made at `count/conformity.py:59`, once for each level.

**Open.** Nothing.

## Other functions

| function | lines | class | remark |
|---|---|---|---|
| `_random_monomials` | 9-18 | part of `TraceFields.data` | a polynomial with random coefficients ≠ 0, as a table (i, j) → coefficient of r^i·z^j |
| `_d_r` | 21-22 | part of `TraceFields.data` | ∂_r, exact |
| `_d_z` | 25-26 | part of `TraceFields.data` | ∂_z, exact |
| `_over_r` | 29-30 | part of `TraceFields.data` | ± division by r, exact; every term must contain r, see (a) |
| `_restrict` | 33-39 | part of `TraceFields.data` | one coordinate is fixed, the rest is a polynomial in the other; 20 places, see (e) |
| `TraceFields.__init__` | 46-60 | part of `TraceFields.data` | makes the two fields |
| `TraceFields.legendre` | 62-68 | part of `TraceFields.data` | P_l moved to the segment, exact, kept in a store |
| `TraceFields._corner` | 76-78 | part of `TraceFields.data` | conclusion 2 |
| `TraceFields._side` | 80-97 | part of `TraceFields.data` | conclusion 1 |
