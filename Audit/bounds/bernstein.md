# bounds/bernstein.py

Bounds, with round-off, for a spline of two variables (t, x) on every cell of a mesh. On a cell the spline is a polynomial. Its Bernstein coefficients on the cell are averages of the spline coefficients, and its values are averages of its Bernstein coefficients. So the largest and the smallest Bernstein coefficient bound it.
The results go to `weights/functions.py` and `weights/tail.py`, that is, to the bounds for the weight functions and their derivatives. They are used in the stages `weights`, `exterior` and `clauses`.
**Notation.** u = 2⁻⁵³; RN is rounding to the nearest double. A *cell* is the closed interval [a, b] between two neighbouring mesh points. The knots of a spline are k₀ ≤ k₁ ≤ …; its degree is d. "Section 8, L7" and the like are entries of `Audit/Common/Assumptions.md`.
**Pair.** Here a pair is a middle and a radius, not a high and a low word (`Audit/Common/Words.md`, sections 1 and 2). A pair (m, r) of doubles *encloses* x if r ≥ 0 and |x − m| ≤ r. If m or r is ±∞ or not a number (NaN), the pair claims nothing. In Lean (`MidRad.Encloses`) a pair with a finite r must also have a finite m; the pairs that the contracts here give have this. No function here returns a radius that is negative or −∞. Arrays of pairs are meant entry by entry.
**Range monitor.** It counts every watched product, quotient or sum of products in which a result can be lost below 2⁻¹⁰⁰⁰, also for arrays of extended precision (`arith/range_monitor_numpy.py:79-98, 129-139`). It also counts every overflow and every invalid operation that NumPy reports (287-288); an overflow inside `einsum` may go unreported (`arith/range_monitor_numpy.md`, `_sum_of_products`; `Audit/Common/Assumptions.md`, section 8, L9), so no contract here relies on such a report. It is started at `driver/worker.py:340-342` before this file is loaded and is never switched off. That this file runs under it is tested at `weights/stage.py:17-18` and `checks/clauses.py:418-420`. The count must be 0: `weights/stage.py:38-43`, `exterior/stage.py:35-42`, `checks/clauses.py:553, 563, 569-571, 971`, `final.py:241-243`.

## `MidRad.__add__` (lines 57-61)

**Assumes.**
- The pair (m₁, r₁) encloses x. *Caller: every use is in `weights/functions.py`, in `decaying_enclosure` (164) and `angular_enclosure` (176-181), partly through `MidRad.__sub__` and `MidRad.__rsub__`. The pairs there come from `SplineCells.__init__`, from `bernstein_hull` (through `_derivative_hulls`, 119-136) and from earlier operations on pairs.*
- The other operand is a pair (m₂, r₂) that encloses y, or a plain number y. A plain number becomes the pair (y, 0) (lines 27-38). *Caller, as above. The only plain number added is 1, at `weights/functions.py:176`.*

Nothing is assumed about size.

**Concludes.** One output, a new pair (m, r). It encloses x + y. If r is finite, then m and all four input numbers are finite, and r ≥ r₁, r ≥ r₂ (`angular_enclosure` takes the floor of a radius from an operand in this way). The operands are not changed. The same function also serves a plain number on the left (line 63); no caller does this.

**Computes.** The sum x + y.
- m = RN(m₁ + m₂)
- r = RN( RN( RN(r₁ + r₂) + RN(8u|m|) ) · (1 + 8u) )

**Why.** Let r be finite. If |m| < 2⁻¹⁰²¹, the sum m₁ + m₂ is exact. Otherwise its error is at most u|m|, and RN(8u|m|) ≥ 7u|m|, also when this number is tiny. Let y₀ be the number before the last product. If y₀ ≥ 2⁻¹⁰²², the three roundings cost a factor of at least (1−u)³, and (1−u)³(1+8u) ≥ 1. If y₀ < 2⁻¹⁰²², the two sums are exact, and the last product does not go below y₀. In both cases r ≥ r₁ + r₂ + u|m|, or r ≥ r₁ + r₂ if the sum is exact.

**Used by.** Directly `weights/functions.py:176, 178, 180`; through the two differences `weights/functions.py:164, 176-179, 181`.

**Open.** Nothing.

## `MidRad.__sub__` (lines 65-66)

**Assumes.** The two operands enclose x and y; the second may be a plain number y. *Caller: `decaying_enclosure` (`weights/functions.py:164`) and `angular_enclosure` (176-179, 181), as for `MidRad.__add__`.*

**Concludes.** One output, a new pair. It encloses x − y. If its radius is finite, all inputs are finite.

**Computes.** The sum of (m₁, r₁) and (−m₂, r₂), by `MidRad.__add__`. The change of sign (lines 54-55) is exact and keeps the radius.

**Why.** (−m₂, r₂) encloses −y. The rest is the contract of `MidRad.__add__`.

**Used by.** `weights/functions.py:164, 176, 177, 178, 179, 181`.

**Open.** Nothing.

## `MidRad.__rsub__` (lines 68-69)

**Assumes.** The pair (m₁, r₁) encloses x; c is a finite plain number that is a double. *Caller: the only use is `weights/functions.py:176`, with c = 1 and x = 2t.*

**Concludes.** One output, a new pair. It encloses c − x. If its radius is finite, all inputs are finite.

**Computes.** The sum of (−m₁, r₁) and (c, 0), by `MidRad.__add__`.

**Why.** (−m₁, r₁) encloses −x. The rest is the contract of `MidRad.__add__`.

**Used by.** `weights/functions.py:176`.

**Open.** Nothing.

## `MidRad.__mul__` (lines 71-76)

**Assumes.** The pair (m₁, r₁) encloses x. The other operand is a pair (m₂, r₂) that encloses y, or a plain number y, taken as (y, 0). *Caller: `decaying_enclosure` (`weights/functions.py:164`) and `angular_enclosure` (175-181). The plain factors are the exponent 1 or 2 (164, tested at 46), the number 2 (176) and the number 1/2 (180, 181).* Nothing is assumed about size.

**Concludes.** One output, a new pair (m, r). It encloses xy. If r is finite, then m and all four input numbers are finite, and r ≥ RN(10⁻³⁰⁰) ≥ 2⁻¹⁰²² (the floor that `decaying_enclosure` and `angular_enclosure` use for `MidRad.upper`). The operands are not changed. A plain number may also stand on the left (line 78); this is used at 164 and 176.

**Computes.** The product xy.
- m = RN(m₁m₂)
- s = RN( RN( RN(|m₁|r₂) + RN(|m₂|r₁) ) + RN(r₁r₂) )
- r = RN( RN( RN(s + RN(32u|m|)) + ε ) · (1 + 32u) ), where ε = RN(10⁻³⁰⁰)

**Why.** Let r be finite. |xy − m₁m₂| ≤ q := |m₁|r₂ + |m₂|r₁ + r₁r₂, and |m − m₁m₂| ≤ u|m| + 2⁻¹⁰⁷⁵. Each term of r passes at most six roundings, and (1−u)⁶(1+32u) ≥ 1. The four small products can lose at most 2⁻¹⁰⁷⁵ each by underflow; ε pays for this and for the 2⁻¹⁰⁷⁵ above. So r ≥ q + u|m| + 2⁻¹⁰⁷⁵.

**Used by.** `weights/functions.py:164, 175, 176, 177, 178, 179, 180, 181`.

**Open.** Nothing.

## `MidRad.upper` (lines 90-92)

**Assumes.**
- The pair (m, r) encloses x. *Caller: `_mixed_bound` (`weights/functions.py:153`), `decaying_enclosure` (163, 164, 165), `angular_enclosure` (181 twice, 183 twice), `tail_enclosures` (`weights/tail.py:133`).*
- At `weights/functions.py:153` the middle m is stored as a complex number whose imaginary part is exactly 0. There the modulus that NumPy returns must be at least (1 − 8u)|m|. *Specification: section 8, L7; source of NumPy 2.5.5; it gives exactly |x| for x + 0i.* At all other uses m is real, and |m| is exact.
- At `weights/functions.py:153` m is 0 or |m| ≥ 2⁻¹⁰⁰⁰. *Test: range monitor (see top); it watches the quotient of line 235, which forms m.*

**Concludes.** One output, an array v of doubles. If v is finite, then m and r are finite and v ≥ |m| + r ≥ |x|. If moreover |m| + r ≥ 2⁻¹⁰²², then v ≥ (1 + 29u)(|m| + r); for the complex middle v ≥ (1 + 20u)(|m| + r). The callers use this reserve for their next roundings. If v is not finite, it is +∞ or NaN and claims nothing. The callers must then not use it as a bound: the numbers that they form from it reach the tests at `weights/tail.py:224, 234`.

**Computes.** An upper bound of |x|: v = RN( RN(|m| + r) · (1 + 32u) ).

**Why.** (1−u)²(1+32u) ≥ 1 + 29u, and (1−8u)(1+29u) ≥ 1 + 20u. If |m| + r < 2⁻¹⁰²², then |m| is exact (a complex m is 0 in this case), the sum is exact, and the product, after rounding, does not go below it.

**Used by.** The lines above.

**Open.** Nothing.

## `_from_balls` (lines 99-108)

**Assumes.**
- The input is a list of Arb balls [M − R, M + R], one for each cell. *Caller: `SplineCells.__init__`, lines 195, 196, 197, 199, 202; these are all calls.*
- Conversion of the Arb numbers M and R to double rounds to nearest. *Specification: section 8, L3; source of python-flint 0.9.0 and documents of FLINT. The program tries it before every unit (`driver/worker.py:256, 370`).*

**Concludes.** One output, an array of pairs. The pair (m, r) of a ball encloses every number of [M − R, M + R]. No assumption on size is needed. The branch for a list of lists (lines 101-103) does the same with two indices; no caller uses it.

**Computes.** A pair around the ball.
- m = RN(M), R' = RN(R)
- r = RN( RN( RN(R'·(1 + 900720u)) + RN(2u|m|) ) + RN(10⁻³⁰⁰) ); 1 + 900720u is the double nearest to 1 + 10⁻¹⁰

**Why.** |M − m| ≤ u|m| + 2⁻¹⁰⁷⁵ and R' ≥ (1−u)R − 2⁻¹⁰⁷⁵. (1−u)⁴(1 + 900720u) ≥ 1 and (1−u)³·2u ≥ u. The summand 10⁻³⁰⁰ pays for all losses by underflow. So r ≥ R + |M − m|. If M or R is too large for a double, r is not finite.

**Used by.** `SplineCells.__init__`, lines 195-202.

**Open.** Nothing.

## `_rational` (lines 111-113)

An exact function. For a finite double v it returns the fraction that is exactly v. For NaN or ±∞ Python raises an error and there is no result. The argument is first converted to a double; this changes nothing, because all arguments are doubles already: the knots are read as doubles (`data/read.py:1116-1119`) and the mesh points are stored as doubles (lines 189-190). They are finite: the knots by the tests of order and end values (`weights/functions.py:50-51`), the mesh by `weights/tail.py:82`; both tests fail for NaN and ±∞. Used at lines 145, 148, 173, 179. The callers use only the equality. Open: nothing.

## `knot_spans` (lines 116-125)

**Assumes.**
- The knots are finite and k₀ ≤ k₁ ≤ …. *Test: `weights/functions.py:50-51`. With NaN the comparison is false and the program stops; both ends are fixed finite numbers. For derivatives the callers drop the first and the last knot, which keeps the order. The knots at `weights/tail.py:120` are constants.*
- The mesh points are finite and strictly increasing. *Test: `weights/tail.py:82`; it fails for NaN and ±∞.*
- For every cell [a, b] the rounded middle z = RN(RN(a+b)/2) is less than b. *Data check: `checks/data_conditions.py:1830-1833`, for the same stored meshes (1863-1865), required at `checks/side_conditions.py:690, 704`.* The function itself does not test it, and it can fail: for the neighbouring doubles a = ½ + 2⁻⁵³ and b = ½ + 2⁻⁵² the rounded middle is b.

**Concludes.** One output, an integer μ for each cell. If the function returns, then d ≤ μ ≤ (number of knots) − d − 2, and k_μ ≤ a < b ≤ k_{μ+1}. If one of the tests at lines 122 and 124 fails, there is no result, and no caller catches the failure and goes on. In the certified run the inequalities k_μ ≤ a, b ≤ k_{μ+1} are tested once more without rounding, for all knot vectors of the ten weight splines and of their derivatives that are used (`checks/data_conditions.py:1822-1827, 1878-1885`). The constant knots of `weights/tail.py:121` are not in that test.

**Computes.** The place of each cell between the knots: μ = (number of knots ≤ z) − 1.

**Why.** Rounding is monotone, so a ≤ z, and z < b by assumption. By definition k_μ ≤ z < k_{μ+1}. By the test at line 122 every knot in the range of the mesh is a mesh point. So k_μ < b lies left of the mesh or is a mesh point, hence k_μ ≤ a. In the same way k_{μ+1} > a gives k_{μ+1} ≥ b.

**Used by.** `bezier_extraction`, line 144.

**Open.** Nothing.

## `blossom` (lines 128-138)

An exact function, in fractions.

**Assumes.**
- k_μ < k_{μ+1}, d ≤ μ ≤ (number of knots) − d − 2. *Callers: `bezier_extraction`, line 151, from the contract of `knot_spans`; `spans_weights`, `checks/data_conditions.py:1850`, called at 1886 only after the test of k_μ ≤ a and b ≤ k_{μ+1} (1883). There the bounds for μ follow from the d+1 equal knots at each end (`weights/functions.py:51-53`).*
- There are d arguments u₁, …, u_d, all fractions. *Callers: both lines form d − j times a and j times b.*

**Concludes.** One output, a list of d+1 fractions w₀, …, w_d with sum 1. They do not depend on the coefficients of the spline. For every choice of coefficients c, Σᵢ wᵢ c_{μ−d+i} = G(u₁, …, u_d). Here G is the polar form of the polynomial p that equals Σ c_j N_j on (k_μ, k_{μ+1}): symmetric, affine in each argument, and G(t, …, t) = p(t). If all arguments lie in [k_μ, k_{μ+1}], then all wᵢ ≥ 0.

**Computes.** De Boor's recursion with a different argument on each level. P⁰ᵢ is the i-th unit vector. For l = 1, …, d and i = l, …, d let v = (u_l − k_{μ−d+i}) / (k_{μ+i+1−l} − k_{μ−d+i}) and Pˡᵢ = (1−v)·Pˡ⁻¹ᵢ₋₁ + v·Pˡ⁻¹ᵢ. The result is Pᵈ_d. For d = 0 it is the list (1).

**Why.** *Indices and divisors.* For l ≤ i ≤ d the two knots have the numbers μ−d+i ≤ μ and μ+i+1−l ≥ μ+1. So their difference is at least k_{μ+1} − k_μ > 0. All numbers lie between μ−d+1 ≥ 1 and μ+d, which is at most the last number. In one level i runs downwards, so Pˡᵢ is made from two lists of level l−1, as in the formula.

*Sum and sign.* Pˡᵢ is a combination of two lists with the factors 1−v and v, so its sum stays 1. If u_l lies in [k_μ, k_{μ+1}], it lies between the two knots; then 0 ≤ v ≤ 1, and no entry becomes negative. The steps do not contain c.

*Step 1, polar forms.* To a polynomial q = Σ_m a_m tᵐ of degree ≤ d belongs Q(u₁, …, u_d) = Σ_m a_m e_m(u₁, …, u_d)/binom(d, m), with e_m the sum of all products of m different arguments. Q is symmetric, affine in each argument, and Q(t, …, t) = q(t).

*Step 2, the recursion gives Q.* Apply the recursion to numbers c instead of unit vectors: c⁰ᵢ = c_{μ−d+i}, cˡᵢ = (1−v)cˡ⁻¹ᵢ₋₁ + v cˡ⁻¹ᵢ. It is linear, so the result is F(u₁, …, u_d) := Σᵢ wᵢ c_{μ−d+i}. Start with c_j = Q(k_{j+1}, …, k_{j+d}). Then
 cˡᵢ = Q(u₁, …, u_l, k_{μ−d+i+1}, …, k_{μ+i−l}).
For l = 0 this is the start. For the step from l−1 to l: cˡ⁻¹ᵢ₋₁ and cˡ⁻¹ᵢ are values of Q that have the arguments u₁, …, u_{l−1}, k_{μ−d+i+1}, …, k_{μ+i−l} in common. The one argument left is the lower knot k_{μ−d+i} in the first and the upper knot k_{μ+i+1−l} in the second. As u_l = (1−v)·(lower knot) + v·(upper knot) and Q is affine, the formula follows. For l = i = d: F = Q(u₁, …, u_d).

*Step 3, equal arguments give the spline.* Let all u_l = t with k_μ < t < k_{μ+1}. The B-splines are defined by N_{μ,0} = 1 (all others of degree 0 are 0 here) and N_{j,k} = ρ_j N_{j,k−1} + (1−ρ_{j+1}) N_{j+1,k−1} with ρ_j = (t−k_j)/(k_{j+k}−k_j); a term with divisor 0 counts as 0. Of degree k only the numbers j = μ−k, …, μ are not 0 on the interval. Put this into Σ_j c_j N_{j,d} and collect the terms with N_{j,d−1}: their factor is ρ_j c_j + (1−ρ_j) c_{j−1}, that is c¹ with j = μ−d+i. Repeat this d times: Σ_j c_j N_{j,d}(t) = c^d_d = F(t, …, t), for every choice of c.

*Step 4, every c comes from a polynomial.* By steps 2 and 3 every polynomial q of degree ≤ d is Σ_j c_j N_{j,d} on the interval, with c_j = Q(k_{j+1}, …, k_{j+d}). So the d+1 functions N_{μ−d,d}, …, N_{μ,d} span a space of dimension d+1 and are linearly independent. Now let c be arbitrary, and p = Σ c_j N_j with polar form G. The numbers G(k_{j+1}, …, k_{j+d}) give the same p, so they are the c_j. By step 2, F = G. ∎

**Used by.** Line 151; `checks/data_conditions.py:1850`.

**Open.** Nothing.

## `bezier_extraction` (lines 141-153)

**Assumes.**
- The assumptions of `knot_spans` on knots and mesh. *Suppliers as there. The only caller is `SplineCells.extraction`, line 213.*
- Numerator and denominator of every exact weight are below 2¹⁰²². *Data check: `checks/data_conditions.py:1857-1858` (at most 1022 binary digits), for the same knots and meshes.*
- Conversion of a FLINT integer P ≥ 0 to double gives a number between (1−2u)P and (1+u)P; so 0 stays 0. *Specification: section 8, L3 with L10; source of python-flint 0.9.0 and Python 3.13: the nearest double. Rounding towards 0 would satisfy it too.*
- No quotient of line 152 is lost by underflow. *Test: range monitor (see top); it watches this quotient.*

**Concludes.** Two outputs.
- W, an array of doubles with one (d+1) × (d+1) block for each cell. For each entry there is an exact weight w with |W − w| ≤ 5u·w, and W = 0 exactly if w = 0. The exact weights are ≥ 0, and those of one row have sum 1.
- The index f = μ − d of the first coefficient that counts on the cell, with 0 ≤ f ≤ (number of coefficients) − d − 1.

*Meaning of the exact weights.* Take any coefficients c and put C_j = Σᵢ w_{ji} c_{f+i} for j = 0, …, d. Then the polynomial p of the spline on the cell [a, b] is p(t) = Σ_j binom(d, j) yʲ(1−y)ᵈ⁻ʲ C_j with y = (t−a)/(b−a). So for every t in the closed cell, p(t) is an average of C₀, …, C_d.

The call that comes from `weights/tail.py:121` is not covered by the data check of size. Its result enters only a test that can stop the program.

**Computes.** Row j holds the weights of `blossom` for the arguments a (d−j times) and b (j times). Each weight P/Q becomes RN( fl(P)/fl(Q) ), where fl is the conversion to double.

**Why.** `knot_spans` puts a and b into [k_μ, k_{μ+1}], so `blossom` gives weights ≥ 0 with sum 1. With t = (1−y)a + yb the polar form, symmetric and affine in each argument, expands to p(t) = G(t, …, t) = Σ_j binom(d, j) yʲ(1−y)ᵈ⁻ʲ G(a, …, a, b, …, b). Each conversion gives a factor in [1−2u, 1+u], the division a factor in [1−u, 1+u]. The quotient of these stays within 5u of 1.

**Used by.** `SplineCells.extraction`, line 213.

**Open.** Nothing.

## `differenced_coefficients` (lines 156-168)

**Assumes.**
- For every entry |a − c| ≤ e, where a is the stored number (extended precision), c the exact real coefficient, and e ≥ 0 or not finite. *Caller, all four calls: `weights/functions.py:131, 134` (`_derivative_hulls`) and `149, 150` (`_mixed_bound`). They start with a = c, the doubles of the data, and e = 0; every later call takes a and e from an earlier call of this function.*
- k_{i+d+1} > k_{i+1} for all i that occur. *Test: `weights/functions.py:50-56`. The end knots occur exactly d+1 times, an inner knot at most d times, and at most d−2 times where second derivatives are used. NaN stops the program.*
- k_{i+d+1} − k_{i+1} ≤ 2 for all i that occur. *Test: the same lines; the knots do not decrease and lie between the two ends, 0 or −1 and 1 (`_check_spline`, conclusion 3).*
- d is a whole number ≥ 1. *Data check: `checks/data_conditions.py:1874`. For a second difference in the same variable the degree is d−1 ≥ 1, by `weights/functions.py:56`.*
- One operation in extended precision has a relative error of at most u. *Specification: `Audit/Common/Assumptions.md`, section 5, `longdouble`: 64 digits, so 2⁻⁶⁴; tested at `arith/float_checks.py:110-117`.*
- No product or quotient of lines 161-167 is lost by underflow. *Test: range monitor (see top); it also watches the arrays of extended precision.*
- `abs` at :163 and :167 is taken of real numbers in extended precision (all four callers start from real arrays, `weights/functions.py:122, 149`). It only clears the sign and is exact.

**Concludes.** Two outputs, D (extended precision) and E (doubles), both shorter by one along the chosen axis. The inputs are not changed. Let c'ᵢ = d(c_{i+1} − cᵢ)/(k_{i+d+1} − k_{i+1}), with the other index fixed. E is ≥ 0 or not finite. Where E is finite, D is finite and |D − c'| ≤ (1 − 8000u)E. The callers need this reserve: they round D to a double and add only RN(2u|D|) to E, and that sum is rounded too (`weights/functions.py:127, 151`). The numbers c' are the coefficients of the derivative of the spline: degree d−1, knots without the first and the last.

**Computes.** With φ = d/(k_{i+d+1} − k_{i+1}):
- F = RN( d / RN(k_{i+d+1} − k_{i+1}) )
- D = the difference a_{i+1} − aᵢ, then times F, both rounded in extended precision
- E = RN( (T₁ + T₂ + T₃)·(1 + 9008u) ) with rounded sums, T₁ = RN(RN(e_{i+1} + eᵢ)·F), T₂ ≥ 0 a further small term from |a_{i+1}| + |aᵢ|, T₃ = 4u·RN(|D|)

**Why.** D = φ(a_{i+1} − aᵢ)·ρ with (1−u)⁴ ≤ ρ ≤ (1−u)⁻⁴. So |D − φ(a_{i+1} − aᵢ)| ≤ (4u + 32u²)|D|. The error of the inputs adds at most φ(e_{i+1} + eᵢ). Each part of E passes at most seven roundings, and (1−u)⁷(1 + 9008u) ≥ 1 + 9000u. So E ≥ (1 + 9000u)(φ(e_{i+1} + eᵢ) + 4u|D|), which is at least 1 + 8900u times the sum of the two errors. Rounding |D| from extended precision to a double (line 167) loses nothing by underflow: D is 0 or at least 2⁻¹⁰⁰⁰, since the monitor watches the product of line 162. If |D| is too large for a double, E is +∞. T₂ is not needed for the claim; only T₂ ≥ 0 is used.

**Used by.** `weights/functions.py:131, 134, 149, 150`.

**Open.** Nothing.

## `cell_ball` (lines 171-174)

An exact function in ball arithmetic. For finite doubles a, b it returns an Arb ball that contains every number between a and b, formed as (a+b)/2 + [−1, 1]·(b−a)/2. That Arb balls contain the exact values is a specification (FLINT). The mesh points are finite by `weights/tail.py:82`. The precision of 128 bits (line 192) changes only the width of the ball, not the inclusion. Used at lines 193 and 194. The caller uses only the inclusion. Open: nothing.

## `cell_ranges` (lines 177-180)

An exact function in ball arithmetic. It receives a function f and the mesh points. For each cell [a, b] it returns an Arb ball that contains f(a) and f(b) and hence all numbers between them. **Assumes:** f is monotone on each cell, and its value on an Arb ball contains the exact value. *Caller: line 202, the only call, with f(x) = 1 − x². The branch at line 198 sends a mesh that has 0 strictly inside a cell to line 199, so here f is monotone on each cell.* **Concludes:** the ball contains f(x) for every x in the cell. Open: nothing.

## `SplineCells.__init__` (lines 186-206)

**Assumes.**
- The mesh points in t are finite, increasing and in [0, 1]; those in x are finite, increasing and in [−1, 1]. *Test: `weights/tail.py:82`, before the only call at `weights/tail.py:117`. It shows more: both meshes go from 0 to 1. NaN and ±∞ fail.*
- Arb balls contain the exact values; the square root is correctly rounded. *Specification: FLINT; IEEE 754.*

**Concludes.** The output is the new object, with these fields:
- `t`, `s`: for every cell and every t in it, the pairs enclose t and 1 − t.
- `x`, `q`, `Q`: for every cell and every x in it, the pairs enclose x, 1 − x² and √(1 − x²).
- `breaks_t`, `breaks_x`: the mesh points, unchanged. `_weights`: an empty store for `SplineCells.extraction`.
- `L0`, `rc`: the two arguments, stored; nobody reads them.

Both branches for `q` are covered. Line 199 (0 strictly inside a cell) is not reached in the certified run, because the mesh in x starts at 0. Nothing is claimed about the width of the pairs. No assumption on underflow is needed.

**Computes.** `t`, `s`, `x`, `q` by `cell_ball` or `cell_ranges` and `_from_balls`. For `Q`, with (m, r) the pair `q`:
- g = RN(√RN(m + r)), l = RN(√max(RN(m − r), 0))
- middle RN(g + l)/2; radius RN( RN( RN(g − l)/2·(1 + 9008u) ) + 9.007u ), where 9.007u stands for RN(10⁻¹⁵)

**Why.** For v = 1 − x²: 0 ≤ v ≤ 1 and m − r ≤ v ≤ m + r, so l(1−3u) ≤ √v ≤ g(1+3u). Hence √v differs from the stored middle by at most (g−l)/2 + 4ug. If g ≤ 2, this is at most (g−l)/2 + 8u, and the summand 9.007u pays for it. If g > 2, then l ≤ 1 + 4u, so g − l ≥ g/2 − 4u, and the factor 1 + 9008u pays. So the claim does not depend on the precision of Arb.

**Used by.** `weights/tail.py:117`. The pairs are read at `weights/functions.py:161, 172, 173` and `weights/tail.py:133`, the mesh in t at `weights/functions.py:141, 182`.

**Open.** Nothing.

## `SplineCells.extraction` (lines 208-214)

An exact function: it stores results and gives them back. `bernstein_hull` relies on it, so its property is stated.

**Assumes.** The axis is `t` or `x`, and the degree belongs to the knots. *Caller: `bernstein_hull`, lines 219 and 220, the only calls.*

**Concludes.** It returns the two outputs of `bezier_extraction` for these knots, this degree and the mesh of this axis, whether formed now or taken from the store. It may add one entry to the field `_weights`.

**Why.** A stored result is taken only if axis, degree and all knots are equal as numbers. The third input, the mesh, is set once per object (lines 189, 190) and nobody changes it. The arrays are handed out without a copy, but their only reader, `bernstein_hull`, does not change them.

**Used by.** Lines 219, 220. **Open.** Nothing.

## `bernstein_hull` (lines 217-237)

**Assumes.**
- The object `cells` comes from `SplineCells.__init__`, and knots, degrees and mesh satisfy the assumptions of `bezier_extraction` in both directions. *Suppliers as there. Caller: `weights/functions.py:127, 151` and `weights/tail.py:121` pass the object made at `weights/tail.py:117`.*
- Each stored coefficient a is real (its imaginary part is 0), and |a − c| ≤ e, where c is the exact real coefficient and e ≥ 0 or not finite. *Caller: `_derivative_hulls` (`weights/functions.py:127-128`) and `_mixed_bound` (151) round the output of `differenced_coefficients` to doubles and add 2u|a| to its bound; that this is enough stands in their sections, `Audit/weights/functions.md`. At `weights/tail.py:121` a is exact and e = 0.*
- In each direction the number of coefficients is (number of knots) − d − 1. *Test: `weights/functions.py:47`; a derivative loses one coefficient, two knots and one degree.*
- Both degrees are at most 12. *Data check: `checks/data_conditions.py:1705-1717`, required at `checks/side_conditions.py:690, 704`.*
- `einsum` of NumPy forms sums of products in some order. *Specification: `Audit/Common/Assumptions.md`, section 5, matrix products.* Lines 226 and 227 have two operands each. So a finite sum of N products has an error of at most ((1+u)ᴺ − 1) times the sum of their moduli. *Contract of `_sum_of_products`, page `arith/range_monitor_numpy.md`; it holds for two operands only.* Nothing is assumed on what `einsum` reports (section 8, L9). The coefficients are stored as complex numbers. That a complex product comes from the four real ones is seen in the source of NumPy 2.5.5 (*specification: section 8, L19*). With three products little would change (bounds (C2) and (C3) in section 5 there; a second reader did the count again: 14 more roundings, and at most 140u·S for the imaginary part).
- For a finite x, hypot(x, 0), if it is finite, and the modulus of x + 0i (:230) return |x|, exactly. *Specification: section 8, L7; source of NumPy 2.5.5 and C11, F.10.4.3.* Much less is needed: the first claim about r survives a relative error of 2⁻⁴¹ in the hypotenuse and of 1/20 in the modulus. If x is ±∞ or NaN, hypot(x, 0) is not finite. *Specification: section 8, L7.*
- NumPy reports an overflow of max B − min B and of max B + min B. *Specification: section 8, L19. Test: range monitor (see top), which counts each report.*
- No product is lost by underflow. *Test: range monitor (see top); it watches the two sums of products, the hypotenuse and the products of lines 235-237.*

**Concludes.** One output, an array of pairs (m, r), one for each cell of the mesh in t times a cell of the mesh in x. The store of `cells` may get new entries.
- m is stored as a complex number; its imaginary part is exactly 0 where m is finite.
- If r is finite, then the real part of m is finite.
- Let p be the polynomial of the exact spline (coefficients c) on the cell. If m and r are finite, then for every point of the closed cell |p(t, x) − m| ≤ r − 2⁻⁴⁵(|m| + r).
- Finer: let S be the largest exact Bernstein coefficient formed from |a| + e instead of c. Then |p(t, x) − m| ≤ r − 850u·S, |m| ≤ (1 + 50u)S and r ≤ (2 + 10⁻¹⁰)S.

The reserve is needed: `real_upper` and `real_lower` (`weights/functions.py:22-33`) round m ± r, and what they add themselves does not always pay for this (m + r < 0; r much larger than |m|). If r is not finite, nothing is claimed. This includes an overflow inside `einsum` that nobody reports: then r is not finite. So no reader of the pair can overlook it: `MidRad.__add__`, `MidRad.__mul__`, `MidRad.upper`, `real_upper` and `real_lower` then give a radius or a result that is not finite. *Later tests:* the numbers that the callers form from it are tested to be finite at `weights/tail.py:224, 234`; the call at `weights/tail.py:121` feeds only the comparison at 122.

**Computes.** The exact object: C_{jn} = Σ_{i,k} w_{ji} w̃_{nk} c_{f+i, f̃+k}, the Bernstein coefficients on the cell; p takes values between their minimum and maximum. The steps, for each cell:
- B_{jn}, G_{jn}, H_{jn}: the same sums with the stored weights and with a, RN(|a| + e), e in place of c, rounded
- m = RN(max B + min B)/2, h = RN(max B − min B)/2
- r = RN( RN( RN(h(1+9008u)) + RN(max H·(1+9008u)) ) + RN(κ·max G) ), κ = RN(10⁻¹³) > 900u

**Why.** *All numbers are finite.* Let r be finite. Then its parts are finite: the hypotenuse, max G and max H. A finite hypotenuse has finite arguments, so h is finite, and then max B and min B are finite (NumPy's maximum and minimum hand on NaN). An overflow in max B − min B or in max B + min B is an event; so with 0 events the real part of m is finite. The second `einsum` had finite operands, otherwise there is an event (`arith/range_monitor_numpy.py:134-135`). The imaginary parts of B are sums of products of finite numbers with a factor 0, so they are always 0, and so is the imaginary part of m.
*The bound.* Each term of a sum has two weights with an error of at most 5u each and passes at most 26 roundings: twice one product and 12 additions; for G one more. So |B − exact sum with a| ≤ 37u·S, max G ≥ (1−37u)S, max H ≥ (1−36u)Q, where Q is the largest exact sum with e.
Replacing a by c costs at most Q. Hence |C_{jn} − m| ≤ Q + (max B − min B)/2 + 39u·S for all j, n.
The first two terms of r are at least (max B − min B)/2 + Q; the last is at least 900u·S. So r ≥ |C_{jn} − m| + 850u·S, and p(t, x) is an average of the C_{jn}.
|m| ≤ (1+37u)(1+u)S, and r ≤ (2 + 10⁻¹⁰)S as h, max H ≤ (1+38u)S. So 2⁻⁴⁵(|m| + r) = 256u(|m| + r) ≤ 850u·S.

**Proved in Lean.** `bounds.bernstein.bernstein_hull.contract` in `bernstein.lean`, with complex arrays. The call at `weights/tail.py:121` passes real arrays; the definition does not model that case. Its result enters only a test that can stop the program.

**Used by.** `weights/functions.py:127` (the spline and its derivatives of order at most 2; the real part of m and r go on as a pair, 129), `weights/functions.py:151` (mixed derivative), `weights/tail.py:121` (only a test that can stop the program).

**Open.** Nothing.

## Other functions

| function | lines | what it is |
|---|---|---|
| `MidRad.__init__` | 27-32 | part of all operations on pairs, also called at `weights/functions.py:129`; stores middle and radius, a missing radius is 0 |
| `MidRad.lift` | 35-38 | part of `MidRad.__add__`, `MidRad.__sub__` and `MidRad.__mul__`: a plain number y becomes the pair (y, 0) |
| `MidRad.__getitem__` | 51-52 | glue: the same index for middle and radius (`weights/functions.py:161, 172, 173`) |
| `MidRad.__neg__` | 54-55 | part of `MidRad.__sub__` and `MidRad.__rsub__`: exact change of sign |
| `bernstein_hull.on_cells` | 224-227 | part of `bernstein_hull`: the two sums of products with the weights |
| `MidRad.shape`, `MidRad.ndim`, `MidRad.__len__` | 41-49 | never called |
| `MidRad.__truediv__`, `MidRad.__pow__`, `MidRad.lower` | 80-88, 94-96 | never called; the powers in `weights/functions.py` act on plain arrays |

There is no proposal in this file.
