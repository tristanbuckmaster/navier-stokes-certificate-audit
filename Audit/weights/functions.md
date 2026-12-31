# weights/functions.py

The weight functions of the certificate live on ℝ³. For y ≠ 0 let R = |y|, t = R/(R + L₀), s = 1 − t, x = y₃/R, Q = √(1 − x²). There are ten *splines* E(t, x), piecewise polynomials on [0, 1] × [−1, 1]: ε and μ (weights s·E and s²·E) and θ_ab, ϖ_ab for a, b ∈ {0, 1} (weight E itself). There are also four *step functions*: a power of s times a number that is constant on each rectangle of a coarse mesh.
This file tests the stored data. Then, on every cell of a finer mesh, it computes bounds, with round-off, for the splines, for the gradients of the weights of ε and μ, and for the second derivatives of θ_ab and ϖ_ab. The results go to `weights/tail.py`, and from there to `exterior/labels.py` and `plane/admissible_charge.py`.
**Notation.** u = 2⁻⁵³; RN is rounding to the nearest double. A *cell* Z = [a, b] × [x₁, x₂] lies between neighbouring mesh points; the mesh covers [0, 1] × [0, 1]. For a *side* σ = ±1 put E^σ(t, x) = E(t, σx). P is the polynomial that equals E^σ inside the cell, used on the closed cell. The *first ring* is the set of cells with a = 0.
**Pair.** (m, r) *encloses* v if |v − m| ≤ r. It encloses v *with reserve* if |v − m| ≤ r − 2⁻⁴⁵(|m| + r). If r is +∞ or not a number (NaN), nothing is claimed.
**Failed test.** It ends the unit of work (`driver/worker.py:401-409`); nobody catches it and goes on. All functions here that round are called only from `weights/tail.py`, directly or through one another, after the tests at `weights/tail.py:101` and `:108`.
**Range monitor.** It counts products, quotients, powers and hypotenuses that fall below 2⁻¹⁰⁰⁰ although no factor is 0 (`arith/range_monitor_numpy.py`). It runs from the start of the process (`driver/worker.py:340-342`) and is never switched off. That it watches this file and `bounds/bernstein.py` is tested at `weights/stage.py:17-18` and `checks/clauses.py:418-420`. The count must be 0: `weights/stage.py:38-43`, `exterior/stage.py:35-42`, `checks/clauses.py:553, 563, 569-571`, `final.py:241-243`.

## `real_upper` (lines 22-26)

**Assumes.** The argument is a pair (m, r) that encloses v with reserve, for each v that is meant. The middle m may be stored as a complex number; then v is compared with its real part. *Caller: at `weights/tail.py:174, 175, 232, 233, 437, 439` the pair is the first output of `decaying_enclosure` or `angular_enclosure`; at `weights/tail.py:122` it is the output of `bernstein_hull` (`bounds/bernstein.py`, its Concludes).* Nothing is assumed about size or underflow.

**Concludes.** One output w (for arrays, entry by entry). If w is finite, then m and r are finite and w ≥ v + 240u(|m| + r). So w is at least the largest value of P on the closed cell. If w is not finite, nothing is claimed; the callers test this at `weights/tail.py:224, 234`. (At `weights/tail.py:122` the result only enters a test that can stop the program.)
Finer: let S be the size of `bernstein_hull` for this pair (the largest exact Bernstein coefficient formed from |a| + e). If w is finite, then w ≥ v + 800uS. No caller needs this finer form now: `Audit/weights/tail.md` uses only 240u(|m| + r) here and 250u(|m| + r) for `real_lower`.
Size: if m is real and w is finite, then |w| ≤ (1 + 20u)(|m| + r) + 10⁻²⁹⁹. (Used in `coefficient_bounds` and `_pair_test` of `weights/tail.py`.)
If the argument is not a pair, it is returned unchanged; no caller uses this branch.

**Computes.** An upper end of the pair, with m' the real and m'' the imaginary part of m:
w = RN( RN( RN( RN(m' + r) + |m''| ) · (1 + 10u) ) + ε ), ε = RN(10⁻³⁰⁰).

**Why.** Let T = |m'| + r. The first sum is at least m' + r − uT, and adding |m''| ≥ 0 does not lower it. The product lowers a number c only if c < 0, by at most 12u|c| ≤ 12u(1+u)T; ε pays for an underflow there. So w ≥ m' + r − 14uT ≥ v + (256 − 14)uT. If r is not finite, w is +∞ or NaN. Finer: `bernstein_hull` gives v ≤ m + r − 850uS and T ≤ (3 + 10⁻⁹)S, so 14uT ≤ 43uS.
*Size.* For real m the sum with |m''| = 0 changes nothing. The three other roundings and the factor 1 + 10u give |w| ≤ (1 + u)³(1 + 10u)T + (1 + u)ε + 2⁻¹⁰⁷⁴, the last amount for an underflow of the product. This is below (1 + 20u)T + 10⁻²⁹⁹.

**Used by.** `tail_enclosures` (`weights/tail.py:122, 174, 175, 232, 233`), `tail_tests` (`weights/tail.py:437, 439`).

**Open.** Nothing.

## `real_lower` (lines 29-33)

**Assumes.** As for `real_upper`. *Caller: `weights/tail.py:122, 174, 175, 232, 233`, the same pairs.*

**Concludes.** One output w. If w is finite, then w ≤ v − 250u(|m| + r). So w is at most the least value of P on the closed cell. Finer, with S as in `real_upper`: w ≤ v − 800uS. w is never +∞. The value −∞ is a true lower bound (at `weights/tail.py:174, 175` it becomes 0, which is right because ε and μ are ≥ 0). NaN claims nothing; NaN and −∞ are refused for θ_ab, ϖ_ab at `weights/tail.py:234`.
Size: if m is real and w is finite, then |w| ≤ (1 + 20u)(|m| + r). (Used in the same places as for `real_upper`.)
If the argument is not a pair, it is returned unchanged; no caller uses this branch.

**Computes.** A lower end of the pair:
w = RN( RN( RN(m' − r) − |m''| ) − RN(κ|m'|) ), κ = RN(10⁻¹⁵).

**Why.** Two numbers ≥ 0 are subtracted from RN(m' − r). RN is monotone, so w ≤ RN(m' − r) ≤ m' − r + u(|m'| + r) ≤ v − 255u(|m'| + r). Finer: v ≥ m − r + 850uS, and the rounding costs at most u(|m| + r) ≤ 4uS.
*Size.* Let m be real, T = |m| + r and z = κ|m| < 9.01uT. Sums and differences have a relative error of at most u, also near 0. If T ≥ 2⁻¹⁰²², then RN(z) ≤ z + uz + 2⁻¹⁰⁷⁵ ≤ 10.1uT, since 2⁻¹⁰⁷⁵ ≤ uT; so |w| ≤ (1 + u)((1 + u)T + 10.1uT) ≤ (1 + 20u)T. If T < 2⁻¹⁰²², all numbers are multiples of 2⁻¹⁰⁷⁴ below 2⁻¹⁰²¹, so the two differences are exact. RN(z) is 0 for z ≤ 2⁻¹⁰⁷⁵ and at most z + 2⁻¹⁰⁷⁵ ≤ 2z otherwise; so |w| ≤ T + 2z ≤ (1 + 20u)T.

**Used by.** `tail_enclosures` (`weights/tail.py:122, 174, 175, 232, 233`).

**Open.** Nothing.

## `_check_spline` (lines 42-66)

An exact function: it only compares stored numbers. Its tests are named as supplier in this file and in `bounds/bernstein.py`, so it is written as a contract.

**Assumes.**
- The degree d is a whole number with 1 ≤ d ≤ 12. *Data check: `checks/data_conditions.py:1705-1717` and `:1874`, required at `checks/side_conditions.py:690, 704`. This function does not test it.*
- The knots k (in t) and l (in x) and the coefficients C are arrays of doubles. *Test: `data/read.py:1116-1119`.*
- q, the demanded smoothness, is 0 or 2. *Caller: 0 at lines 87, 88, and 2 at lines 98, 99.*

**Concludes.** No value is returned and nothing is changed. If the call returns, then:
1. The stored power of s is the given one: 1 for ε, 2 for μ, 0 for θ_ab and ϖ_ab.
2. C is a finite array of 64-bit numbers with (number of knots − d − 1) entries in each direction.
3. The knots are finite and do not decrease. The first d+1 are equal to the left end (0 in t, −1 in x), the last d+1 are equal to 1, and no further knot has these values. Every other value occurs at most d − q times. Hence d ≥ q.
4. The knots in x are symmetric: l = −(l reversed).
5. For ε, μ, θ_ab: C ≥ 0. For ϖ_ab this is not demanded.
6. For ε, μ (q = 0): the coefficients of the first row, C₀ⱼ, are all equal.
7. For θ_ab, ϖ_ab (q = 2): t\* is a knot in t, and all rows i with kᵢ < t\* consist of the one number C₀₀. Here t\* > 0 is the number `tstar` of the data (line 76).

What the callers use of this, in mathematics:
- (a) E is continuous (q = 0), or has continuous derivatives up to order 2 in each variable, mixed ones too (q = 2).
- (b) All knot differences by which `differenced_coefficients` divides are > 0, for one difference in each variable (q = 0) and for two (q = 2).
- (c) E^(−1) is the spline with the same knots and the coefficients in reversed order in x.
- (d) ε, μ, θ_ab ≥ 0. For ε and μ, E(0, x) does not depend on x. For θ_ab and ϖ_ab, E is constant for t ≤ t\*.

**Computes.** Comparisons. The sign of a rounded difference of two doubles is the sign of the exact difference, so line 50 has no error. A NaN makes each comparison false and stops the program.

**Why.** (a): a spline of degree d has d − p continuous derivatives at a knot of multiplicity p. (b): a difference spans d+1 (then d) neighbouring knots after the end knots are dropped, more than any multiplicity. (c): x → −x carries the B-splines of symmetric knots into each other in reversed order. (d): the B-splines are ≥ 0 with sum 1; at t = 0 only the first is not 0; for t < t\* only those with kᵢ < t\* are not 0.

**Used by.** `check_weight_functions`, lines 87, 88, 98, 99.

**Open.** Nothing.

## `check_weight_functions` (lines 69-108)

An exact function: comparisons of stored numbers, no rounding that matters.

**Assumes.** The assumptions of `_check_spline`, with the suppliers there. *Caller: `weights/tail.py:101`, the only call; the data come from `Data.weight_functions` (`data/read.py:1111-1126`).*

**Concludes.** No value is returned and nothing is changed. If the call returns, then:
1. There is exactly one tail level, a whole number L ≥ 0, and one piece (ε, μ, four step functions, a number η), which belongs to it. η is finite and > 0.
2. The thirteen numbers named in line 17 are finite and > 0. They are t₀, …, t₄, th₂, w₀, c_μ, c, L₀, θ_R, ϖ_R and t\*. Moreover c < 1, c_μ < 1 and θ_R ≥ c.
3. The coarse mesh: its points in t increase strictly from 0 to 1, those in x increase strictly from −1 to 1, are symmetric about 0, and contain 0. All are finite.
4. The ten splines ε, μ, θ_ab, ϖ_ab have the properties 1 to 7 of `_check_spline`.
5. The four step functions have the powers of s of line 15: 0 for `th1` and `rho`, −1 for `lb`, +1 for `DD`. Each has one finite number > 0 for each rectangle of the coarse mesh.
6. All coefficients of θ_ab are ≥ c, so θ_ab ≥ c everywhere. θ₀₀ is the constant θ_R, and ϖ₀₀ is the constant ϖ_R.
7. The coefficients of θ_ba are those of θ_ab in reversed order in x; the same for ϖ. So θ_ba(t, x) = θ_ab(t, −x), *provided* that the two have the same degree and the same knots.

*Not tested here, and where it is:*
- the proviso in 7: `checks/side_conditions.py:444-455`, called at `:654`, required at `:690, 704`;
- the degree: see `_check_spline`;
- the number `cex` of the same data file: `weights/tail.py:315`, `exterior/labels.py:142`;
- that the breaks are points of the finer mesh: `weights/tail.py:81`;
- that the double 4·th₂ is finite: **nowhere**. Conclusion 2 gives only that th₂ itself is finite. `tail_enclosures` divides by 4·th₂ (`weights/tail.py:204`) and names this as an assumption that no line tests (**[warning]** there; `LIMITS.md`, row 37). The example and the size at which it matters stand there (`Audit/weights/tail.md`); on this data it holds, th₂ = 0.04. For the doubles 2t₀, …, 2t₄ and 2η, by which it also divides, nothing is needed (step 1a of the proof there).

A test t\* < 1 is absent and not needed: t\* is a knot, so t\* ≤ 1, and for t\* = 1 all θ_ab, ϖ_ab are constant.

**Computes.** The comparisons above. NaN fails each of them, and ±∞ fails the tests of finiteness or the fixed ends of the meshes.

**Why.** Each item is read off the lines: 1 from 73-75, 85, 86; 2 from 76-79; 3 from 81-83; 4 from 87, 88, 98, 99; 5 from 89-94; 6 from 100, 107, 108; 7 from 101-106. The value of a spline is an average of its coefficients; this gives the statements about θ₀₀, ϖ₀₀ and θ_ab ≥ c.

**Used by.** `tail_enclosures` (`weights/tail.py:101`), before everything else. Later lines use the signs in denominators and roots (`weights/tail.py:183-218, 442`) and the shapes and meshes in this file.

**Open.** Nothing.

## `spline_breaks` (lines 111-116)

An exact function. Two outputs: the sorted lists, without repetition, of all points at which one of the ten splines or four step functions can change its formula, in t and in x. These are the points of the coarse mesh and all knots of ε, μ, θ_ab, ϖ_ab; the step functions change only at the coarse mesh. Nothing is rounded and nothing is changed. **Assumes:** the arrays are doubles (*test: `data/read.py:1116-1119`*) and finite (*test: line 101 of `weights/tail.py`, before the call at 108*). The comparison with the mesh would not replace this: a NaN in x is dropped there by the condition x ≥ 0. **Used by:** `weights/tail.py:108`, which stops unless each point in t and each point x ≥ 0 is a mesh point (`:81`). Then every spline is one polynomial on each cell. The same test is made a second time with the call at `checks/side_conditions.py:562` (`:563-567`, `:666-668`, required at `:690, 704`). **Open.** Nothing.

## `_derivative_hulls` (lines 119-136)

**Assumes.**
- `cells` was made by `SplineCells.__init__` for a mesh from 0 to 1 in t and in x that contains all breaks of the spline ≥ 0. *Caller: line 160 and line 171 pass on the object made at `weights/tail.py:117`. Test: `weights/tail.py:81, 82`.*
- The spline has the properties 2 to 4 of `_check_spline`: q = 0 is enough for order 1, and q = 2 for order 2. *Caller: line 160 has order 1 for ε, μ (q = 0); line 171 has order 2 for θ_ab, ϖ_ab (q = 2). Test: lines 47-57, run by `weights/tail.py:101`.*
- σ is 1 or −1, and the order is 1 or 2. *Caller: line 160 with σ from `weights/tail.py:153`; line 171 with σ = 1.*
- The coefficients D and bounds E of `differenced_coefficients` satisfy |D − c'| ≤ (1 − 8000u)E, with c' the exact coefficients of the derivative. *`Audit/bounds/bernstein.md`, its Concludes.*
- What `bernstein_hull` needs besides: degrees at most 12, exact weights whose numerators and denominators are below 2¹⁰²², and in each cell a rounded middle below the right end. *Data checks: `checks/data_conditions.py:1705-1717` and `1830-1833, 1857-1858`; the last two are made for the knots of the spline and of all derivatives used here (1878), required at `checks/side_conditions.py:690, 704`.*
- No product is lost by underflow. *Test: range monitor (see top). It watches line 127 and the products inside `differenced_coefficients`.*
- The library facts of `bernstein_hull` and `bezier_extraction` that enter here. *Specification: `Audit/Common/Assumptions.md`, section 8, L3 and L7; page `Audit/bounds/bernstein.md`.*

**Concludes.** One output: for each (i, j) with i + j ≤ order an array of pairs (m, r), one pair for each cell, with m real. For every point (t, x) of the closed cell the pair encloses the derivative ∂ₜⁱ∂ₓʲP(t, x) with reserve, also in the finer form with S of `bernstein_hull`. (For ε and μ the first derivatives can jump at a knot; P is always the polynomial of the cell.) r is ≥ 0, +∞ or NaN. If r is finite, so is m. The spline is not changed; the store of `cells` may get new entries.

**Computes.** The exact object: the largest and the least Bernstein coefficient of ∂ₜⁱ∂ₓʲP on the cell. The steps:
- a = the coefficients C, in reversed order in x if σ = −1, in extended precision, without error; e = 0.
- i differences in t, then j differences in x, by `differenced_coefficients`; each lowers the degree by 1 and drops the first and the last knot.
- a' = RN(a) and e' = RN(e + 2u·RN(|a|)); then `bernstein_hull` with a' and e'; the real part of the middle and the radius are kept.

**Why.** The formula for the derivative of a spline gives the exact coefficients c' of ∂ₜⁱ∂ₓʲE^σ; for σ = −1 see (c) of `_check_spline`. `bernstein_hull` needs |a' − c'| ≤ e'. Without a difference a' = c' and e' ≥ 0. Otherwise |a' − c'| ≤ u|a| + (1 − 8000u)e, and e' ≥ (1 − u)(e + 2u(1 − u)|a|), which is larger. If a' is infinite, so is e', and nothing is claimed.

**Used by.** `decaying_enclosure` (160), `angular_enclosure` (171).

**Open.** Nothing.

## `_inverse_t` (lines 139-143)

**Assumes.** The mesh points in t are finite and increase strictly from 0 to 1. *Test: `weights/tail.py:82`, before the object is made at `weights/tail.py:117`. NaN and ±∞ fail.*

**Concludes.** Two outputs, columns with one entry for each interval [a, b] in t.
- The first is true exactly if a = 0, that is, on the first ring.
- The second, inv, is 0 if a = 0. If a > 0, then inv ≥ (1 + 7u)/a, so inv ≥ (1 + 7u)/t for all t in [a, b]; inv may be +∞. It is never NaN.

The value 0 on the first ring is no bound of 1/t. Each caller must treat this ring in another way, and both do: line 163 takes another number there; at line 184 the ring gets the value 0 because the function is constant there.

**Computes.** The bound of 1/t: inv = RN( RN(1/a) · (1 + 10u) ) for a > 0.

**Why.** (1 − u)²(1 + 10u) ≥ 1 + 7u. As a ≤ 1, the quotient is ≥ 1, so there is no underflow.

**Used by.** `decaying_enclosure` (162), `angular_enclosure` (174; only the second output).

**Open.** Nothing.

## `_mixed_bound` (lines 146-153)

**Assumes.** The same as `_derivative_hulls`, for one difference in t and one in x. *Caller: line 163, the only call, with ε or μ (q = 0): d ≥ 1 and every multiplicity ≤ d, so (b) of `_check_spline` holds. The bound |D − c'| ≤ (1 − 8000u)E of `differenced_coefficients` (`Audit/bounds/bernstein.md`, its Concludes) and the range monitor are used in the same way (lines 149-151).*
- The modulus that NumPy gives for a complex array has a small relative error. Here the middle is stored as a complex number, so this error enters through `MidRad.upper`. *Specification: `Audit/Common/Assumptions.md`, section 8, L7; source of NumPy 2.5.5; page `Audit/bounds/bernstein.md`.*

**Concludes.** One output, an array with one number v for each cell. If v is finite, then v ≥ |∂ₜ∂ₓP(t, x)| at every point of the closed cell. Otherwise v is +∞ or NaN and claims nothing.

**Computes.** The exact object: a bound of the mixed derivative on the cell. First the difference in t, then the one in x, both by `differenced_coefficients`; then a' and e' as in `_derivative_hulls`; then `bernstein_hull` with degree d − 1 in both variables; then `MidRad.upper` of the pair.

**Why.** As for `_derivative_hulls`, then the contract of `MidRad.upper`. In Lean: `MixedBound.mixed_bound.contract` (`Audit/Common/MixedBound.lean`). (`_derivative_hulls.contract` of order 2 cannot be used for this: it asks for d ≥ 2 and for positive gaps of the second differences.)

**Used by.** `decaying_enclosure` (163). The numbers are formed for all cells but used only on the first ring.

**Open.** Nothing.

## `decaying_enclosure` (lines 156-165)

**Assumes.**
- The spline is ε or μ of the piece, with the power e = 1 or e = 2. It has the properties 1 to 6 of `_check_spline` with q = 0. *Caller: `weights/tail.py:154, 156`. Test: lines 87, 88, run by `weights/tail.py:101`.*
- `cells` as in `_derivative_hulls`; its pairs `s` and `Q` enclose 1 − t and √(1 − x²) on each cell. *`SplineCells.__init__`, `bounds/bernstein.py`, its Concludes.*
- NumPy's hypotenuse of two finite doubles ≥ 0 has a relative error of at most 50u, if the exact value is at least 2⁻¹⁰²² and the result is finite. *Specification: `Audit/Common/Assumptions.md`, section 8, L7 (≤ 3u); source of NumPy 2.5.5 and manual of the GNU C library.* With 100u, G would still be at least the root. If one argument is +∞ or NaN, the result is +∞ or NaN. *Specification: L7; NumPy calls the function of the C library, and C11, F.10.4.3 says it. (If one argument is infinite and the other NaN, the result is +∞.)*
- No product and no hypotenuse is lost by underflow. *Test: range monitor (see top). It watches lines 163 and 165.*

**Concludes.** Two outputs, for each cell.
1. A pair that encloses P(t, x) with reserve, for every point of the closed cell. It is the output of `bernstein_hull` for the spline itself, so the finer form with S holds too. (The callers use the pair only through `real_upper` and `real_lower`, and do not need the finer form.)
2. A number G. If G is finite, then for every point (t, x) of the closed cell with t > 0
 G ≥ (1 + 60u) · √( (s·P_t − e·P)² + Q²·(P_x/t)² ).
 G is ≥ 0, +∞ or NaN.

Meaning: let f(y) = sᵉ·E^σ(t, x), the weight that belongs to ε or μ. Wherever f is differentiable and y ≠ 0, |∇f(y)| ≤ (s^(e+1)/L₀)·G. Nothing is said here about y = 0. A value that is not finite reaches the table that `weights/tail.py:224` tests: G and the pair enter it in the class beyond the level, for both sides, also through a product with 0, which gives NaN.

**Computes.** The exact object is the root in 2. With D_ij the pairs of `_derivative_hulls` for order 1:
- A = `MidRad.upper` of the pair s·D₁₀ − e·D₀₀
- g = the number of `_mixed_bound` on the first ring; g = RN( `MidRad.upper`(D₀₁) · inv ) on the other rings, inv from `_inverse_t`
- B = RN( `MidRad.upper`(Q) · g )
- G = RN( hyp(A, B) · (1 + 90u) ), hyp the hypotenuse of NumPy

**Why.** *Exact part.* ∂_R t = s²/L₀ and s/(L₀t) = 1/R give |∇f| = (s^(e+1)/L₀) times the root. For a > 0 use 1/t ≤ 1/a. For a = 0: P_x(0, x) = 0 by 6 of `_check_spline`, so |P_x(t, x)| ≤ t·sup|P_tx| on the cell. (In Lean: `MixedBound.first_ring_zero`, `MixedBound.first_ring_deriv` and `MixedBound.mixed_bound.contract` in `Audit/Common/MixedBound.lean` are the facts behind the three assumptions `Px_zero`, `Px_deriv`, `mixed_bound` of `decaying_enclosure.contract`; `DecayFirstRing.decaying_on_cell` (`Audit/Common/DecayFirstRing.lean`) puts them into that theorem.)
*Rounding.* The radii of the pair s·D₁₀ − e·D₀₀ and of `Q` are at least about 10⁻³⁰⁰, so `MidRad.upper` has the reserve 29u: A ≥ (1 + 29u)|s·P_t − e·P| and B ≥ (1 + 27u)·Q|P_x|/t. The hypotenuse grows with both arguments. (1 + 27u)(1 − 50u)(1 + 90u)(1 − u) ≥ 1 + 60u.
*Infinite values.* Let G be finite. Then hyp(A, B) is finite, and so are A and B. So the error bound may be used. An infinite result needs no other test: then G is not finite, claims nothing, and is refused at `weights/tail.py:224`.

**In Lean.** `DecayFirstRing.decaying_on_cell` (`Audit/Common/DecayFirstRing.lean`) starts from the calls of `_derivative_hulls` (order 1) and `_mixed_bound` and from conclusion 6 of `_check_spline`. At each point of the cell with t > 0 it bounds the root of the page from above, with the derivatives of the polynomial of the cell. The data facts of the spline, the facts on s and Q and the conditions against underflow are its assumptions.

**Used by.** `tail_enclosures` (`weights/tail.py:154, 156`; the pair at 174, 175, the number G at 176, 203, 214), `tail_tests` (`weights/tail.py:437-439`).

**Open.** Nothing.

## `angular_enclosure` (lines 168-184)

**Assumes.**
- The spline is θ_ab or ϖ_ab, with the properties 1 to 5 and 7 of `_check_spline`, q = 2. *Caller: `weights/tail.py:230, 231`. Test: lines 98, 99, run by `weights/tail.py:101`.*
- The third argument is the number t\* of the data, t\* > 0. *Caller: the same two lines. Test: line 77.* So t\* is a knot (line 64) and hence a mesh point (`weights/tail.py:81`). Every interval [a, b] of the mesh has b ≤ t\* or a ≥ t\*.
- `cells` as in `_derivative_hulls`; its pairs `t`, `s`, `x`, `q`, `Q` enclose t, 1 − t, x, 1 − x², √(1 − x²). *`SplineCells.__init__`, `bounds/bernstein.py`, its Concludes.*
- NumPy's square of an array has a relative error of at most 30u, if the exact value is at least 2⁻¹⁰²² and the result is finite; the square of ±∞ or NaN is not finite. *Specification: `Audit/Common/Assumptions.md`, section 8, L7 (one rounded product, so u); source of NumPy 2.5.5.* An error of 30u gives the reserve 1 + 90u of conclusion 2. `tail_enclosures` needs only 1 + 70u (`Audit/weights/tail.md`), and for this an error of 50u is enough: (1 + 27u)(1 − 50u)(1 + 7u)²(1 − u)²(1 + 90u) ≥ 1 + 70u. With 100u, d₂ would still be at least M/t².
- No product and no square is lost by underflow. *Test: range monitor (see top). It watches lines 181 and 184 and the products inside `MidRad`.*

**Concludes.** Two outputs, for each cell.
1. A pair that encloses P(t, x) with reserve, for every point of the closed cell, also in the finer form with S, as in `decaying_enclosure`.
2. A number d₂. If b ≤ t\*, then d₂ = 0, and P is constant on the cell. If a ≥ t\* and d₂ is finite, then for every point (t, x) of the closed cell
 d₂ ≥ (1 + 90u) · M/t², M = max( |h₁ + h₂|/2 + √( ((h₁ − h₂)/2)² + h₃² ), |h₄| ), with
 h₁ = ts((1 − 2t)P_t + ts·P_tt) − ts·P_t, h₂ = (1 − x²)P_xx − x·P_x + ts·P_t, h₃ = Q(ts·P_tx − P_x), h₄ = ts·P_t − x·P_x.

Meaning: for f(y) = E(t, x) the matrix of second derivatives satisfies ‖D²f(y)‖ ≤ (s²/L₀²)·d₂. This holds on the axis x = 1 too, and at y = 0, where f is constant. A value that is not finite is refused at `weights/tail.py:234`.

**Computes.** The exact object is M/a². With D_ij the pairs of `_derivative_hulls` for order 2 and side 1:
- pairs for h₁, h₂, h₃, h₄ by the operations of `MidRad`, from D_ij and the pairs of `cells`
- α, β, γ, δ = `MidRad.upper` of the pairs for (h₁ + h₂)/2, (h₁ − h₂)/2, h₃, h₄
- S = RN( RN√( RN(sq β + sq γ) ) · (1 + 90u) ), sq the square of NumPy
- M' = max( RN(α + S), δ ); a NaN stays a NaN
- d₂ = RN( RN( M' · sq(inv) ) · (1 + 90u) ) if b > t\*, and 0 otherwise; inv from `_inverse_t`

**Why.** *Exact part.* In the orthonormal frame of the directions R, polar angle, azimuth, the matrix R²·D²f consists of the block with rows (h₁, −h₃), (−h₃, h₂) and the number h₄. Its norm is at most M, and 1/R² = s²/(L₀²t²).
*Constant part.* If b ≤ t\*, use (d) of `_check_spline`. If a = 0, then b ≤ t\*, because t\* > 0; so the value 0 of inv on the first ring is never used.
*Rounding.* The radius of each of the four pairs is at least about 10⁻³⁰⁰, so `MidRad.upper` has the reserve 29u. S ≥ (1 + 90u) times the exact root, M' ≥ (1 + 27u)M, and (1 + 27u)(1 − 30u)(1 + 7u)²(1 − u)²(1 + 90u) ≥ 1 + 90u.
*Infinite values.* Let b > t\* and d₂ be finite. As inv ≥ 1, M' is finite: a product of +∞ or NaN with a number ≥ 1 is not finite. Then δ, α + S and all numbers under the root are finite, since α, β, γ, δ ≥ 0 and nothing can cancel. So the error bounds may be used.

**Used by.** `tail_enclosures` (`weights/tail.py:230, 231`; the pair and d₂ at 232, 233). The numbers go on to `weights/tail.py:257-261`, `exterior/labels.py:184-195, 238-245` and `plane/admissible_charge.py:122`.

**Open.** Nothing.

## `step_on_cells` (lines 187-195)

An exact function; the only rounded number is a proposal.

**Assumes.** The coarse mesh and the table of the step function have the properties 3 and 5 of `check_weight_functions`. *Caller: `weights/tail.py:159`, the only call, after `weights/tail.py:101`.* σ is 1 or −1. *Caller: `weights/tail.py:153`.*

**Concludes.** One output, an array with one number for each cell. If the call returns, each closed cell lies in one closed rectangle of the coarse mesh, and the number is the entry c of the table for this rectangle, or for the rectangle reflected at x = 0 if σ = −1. So the step function is c·sᵖ at every point (t, σx) with (t, x) inside the cell, with p from line 15. The factor sᵖ is **not** in the result. All numbers are finite and > 0. On a line between two rectangles the step function has the value of one of them; which one is a matter of its definition.

**Computes.** The rounded middle of the cell proposes the rectangle. The test at lines 192-194 decides: it compares the ends of the cell with the ends of the rectangle, without rounding. A wrong proposal, also one outside the table, stops the program.

**Why.** For σ = −1 the table is read in reversed order in x. By the symmetry of the coarse mesh the j-th rectangle from the right is the mirror image of the j-th from the left.

**Used by.** `tail_enclosures` (`weights/tail.py:159`), for the four step functions and both sides.

**Open.** Nothing.

## `support_indicator` (lines 198-208)

An exact function, apart from the rounded middle of a cell.

**Assumes.**
- The spline has the properties 2 to 4 of `_check_spline`. *Caller: `weights/tail.py:155, 157`, with ε and μ, after `weights/tail.py:101`.*
- All knots in [0, 1] are mesh points. *Test: `weights/tail.py:81`.*
- For each interval [a, b] of the mesh, in t and in x, the rounded middle z satisfies a ≤ z < b. *Data check: `checks/data_conditions.py:1830-1833`, for the same stored meshes (`:1863-1865`), required at `checks/side_conditions.py:690, 704`.* This function does not test it, and it can fail for two neighbouring doubles (`Audit/bounds/bernstein.md`, `knot_spans`).

**Concludes.** One output, an array of truth values, one for each cell. If it is false, then E^σ = 0 on the whole closed cell. If it is true, nothing is claimed.
For ε and μ more follows. E^σ ≥ 0 has a minimum at each point of such a cell, so the gradient of the weight is 0 there, wherever it exists. The callers use both: on such a cell they replace the upper bound and the gradient bound by 0, and leave out the terms that are needed only where the weight is not 0.

**Computes.** The knot interval [k_μ, k_{μ+1}) that contains z, in t and in x. True if one of the (d+1)² coefficients of the B-splines that are not 0 there is not 0. For σ = −1 the coefficients are taken in reversed order in x.

**Why.** No knot lies strictly between a and b, so k_μ ≤ a and b ≤ k_{μ+1}. The d+1 equal knots at each end give d ≤ μ ≤ (number of knots) − d − 2, so no index leaves the table or wraps around. Only the B-splines number μ − d, …, μ are not 0 on the open cell. E is continuous, which gives the closed cell.

**Used by.** `tail_enclosures` (`weights/tail.py:155, 157`; used at 174-176, 182, 199, 209), `tail_tests` (`weights/tail.py:437-439`).

**Open.** Nothing.

## Other functions

| function | lines | what it is |
|---|---|---|
| `_unit_mesh` | 36-39 | part of `check_weight_functions` (lines 81, 82): a list increases strictly from the given left end to 1; NaN and ±∞ fail |

The two constants are part of the contracts above: the powers of s (line 15) and the names of the thirteen positive numbers (line 17). The constant of line 19 is 2u. There is no proposal in this file, except the middle in `step_on_cells`, and no function that is never called.
